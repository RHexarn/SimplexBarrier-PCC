/-
  SimplexBarrier-PCC v6 — Lean 4 String-Level Galois Canonicalizer Differential Oracle
  ====================================================================================
  Standalone runnable oracle (`lean --run tests/lean_canon_oracle.lean` from repo root)
  containing the EXACT verbatim definitions of `SimplexBarrierPCC.galoisCanonicalize`
  proven sound in `SimplexBarrierPCC.lean` (Theorem 19: `galoisCanonicalize_sound`).

  Stdin protocol (one query per line):
    <ci> <raw_path>
  where <ci> is `0` (case-sensitive POSIX) or `1` (ASCII case-insensitive NTFS/APFS-CI).

  Stdout protocol (one answer per line):
    1 <canon_path>   (if accepted)
    0 -              (if rejected)

  Evaluates against the standard 5-entry test alias table and `/safe/` prefix for
  3-way Lean 4 <-> C99 <-> Python bit-exact differential testing.
-/

namespace SimplexBarrierPCCOracle

def MAX_PATH : Nat := 256
def MAX_DECODE_PASS : Nat := 4
def MAX_ALIAS_HOPS : Nat := 8

def isSafeSegChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
  ('0' ≤ c && c ≤ '9') || c == '.' || c == '_' || c == '-'

def validSegment (seg : String) : Bool :=
  !seg.isEmpty && seg != "." && seg != ".." &&
  !seg.endsWith "." && seg.toList.all isSafeSegChar

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def asciiFold (ci : Bool) (c : Char) : Char :=
  if ci && 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def asciiFoldStr (ci : Bool) (s : String) : String :=
  if ci then String.ofList (s.toList.map (asciiFold true)) else s

def decodeOnceAux : List Char → List Char → Bool → Option (List Char × Bool)
  | [], acc, changed => some (acc.reverse, changed)
  | c :: rest, acc, changed =>
    if c.toNat < 0x20 || c.toNat >= 0x7F then none
    else if c == '%' then
      match rest with
      | c1 :: c2 :: rest' =>
        match hexVal c1, hexVal c2 with
        | some hi, some lo =>
          let dec := hi * 16 + lo
          if dec < 0x20 || dec >= 0x7F then none
          else decodeOnceAux rest' (Char.ofNat dec :: acc) true
        | _, _ => none
      | _ => none
    else
      decodeOnceAux rest (c :: acc) changed

def decodeOnce (s : String) : Option (String × Bool) :=
  match decodeOnceAux s.toList [] false with
  | none => none
  | some (cs, changed) =>
    if cs.length >= MAX_PATH then none
    else some (String.ofList cs, changed)

def decodeIter : Nat → String → Option String
  | 0, _ => none
  | k + 1, cur =>
    match decodeOnce cur with
    | none => none
    | some (next, changed) =>
      if !changed then
        if next.toList.contains '%' then none else some next
      else
        decodeIter k next

def splitSlashAux : List Char → List Char → List String → List String
  | [], cur, acc => (String.ofList cur.reverse :: acc).reverse
  | '/' :: rest, cur, acc => splitSlashAux rest [] (String.ofList cur.reverse :: acc)
  | c :: rest, cur, acc => splitSlashAux rest (c :: cur) acc

def splitSlash (cs : List Char) : List String :=
  splitSlashAux cs [] []

def isCanonicalConfigPath (p : String) (allowTrailingSlash : Bool) : Bool :=
  let cs := p.toList
  if cs.length < 2 || cs.length >= MAX_PATH then false
  else
    match cs with
    | '/' :: rest =>
      let lastIsSlash := cs.getLast? == some '/'
      if !allowTrailingSlash && lastIsSlash then false
      else
        let bodyRest := if allowTrailingSlash && lastIsSlash then rest.dropLast else rest
        if bodyRest.isEmpty || bodyRest.getLast? == some '/' then false
        else (splitSlash bodyRest).all validSegment
    | _ => false

def aliasesValidAux (ci : Bool) (seen : List String) : List (String × String) → Bool
  | [] => true
  | (ak, atgt) :: rest =>
    if !isCanonicalConfigPath ak false || !isCanonicalConfigPath atgt false then false
    else
      let folded := asciiFoldStr ci ak
      if seen.contains folded then false
      else aliasesValidAux ci (folded :: seen) rest

def aliasesValid (aliases : List (String × String)) (ci : Bool) : Bool :=
  aliasesValidAux ci [] aliases

def parseRawSegsAux : List Char → List Char → List String → Option (List String)
  | [], cur, acc =>
    if cur.isEmpty then some acc.reverse
    else
      let seg := String.ofList cur.reverse
      if seg == "." then some acc.reverse
      else if validSegment seg then some (seg :: acc).reverse
      else none
  | c :: rest, cur, acc =>
    if c == '\\' then none
    else if c == '/' then
      if cur.isEmpty then parseRawSegsAux rest [] acc
      else
        let seg := String.ofList cur.reverse
        if seg == "." then parseRawSegsAux rest [] acc
        else if validSegment seg then parseRawSegsAux rest [] (seg :: acc)
        else none
    else
      parseRawSegsAux rest (c :: cur) acc

def buildCanonSegs (s : String) : Option (List String) :=
  match s.toList with
  | c :: rest =>
    if c == '/' then
      match parseRawSegsAux rest [] [] with
      | none => none
      | some segs => if segs.isEmpty then none else some segs
    else none
  | [] => none

def joinSegs : List String → String
  | [] => ""
  | s :: rest => "/" ++ s ++ joinSegs rest

def buildCanonFromRaw (s : String) : Option String :=
  match buildCanonSegs s with
  | none => none
  | some segs =>
    let res := joinSegs segs
    if res.toList.length >= MAX_PATH then none
    else some res

def slashBoundaryOk : List Char → Bool
  | [] => true
  | c :: _ => c == '/'

def aliasMatches (ci : Bool) (cur ak : String) : Bool :=
  let cList := cur.toList
  let aList := ak.toList
  let clen := cList.length
  let alen := aList.length
  if alen == 0 || clen < alen then false
  else
    let prefEq := (cList.take alen).map (asciiFold ci) == aList.map (asciiFold ci)
    prefEq && slashBoundaryOk (cList.drop alen)

def findBestAliasAux (ci : Bool) (cur : String) (best : Option (String × String)) :
    List (String × String) → Option (String × String)
  | [] => best
  | (ak, atgt) :: rest =>
    let best' :=
      if aliasMatches ci cur ak then
        match best with
        | none => some (ak, atgt)
        | some (bk, _) =>
          if ak.toList.length > bk.toList.length then some (ak, atgt) else best
      else best
    findBestAliasAux ci cur best' rest

def findBestAlias (ci : Bool) (cur : String) (aliases : List (String × String)) :
    Option (String × String) :=
  findBestAliasAux ci cur none aliases

def resolveAliasesAux (ci : Bool) (aliases : List (String × String)) : Nat → String → Option String
  | 0, cur =>
    match findBestAlias ci cur aliases with
    | none => some cur
    | some _ => none
  | hops + 1, cur =>
    match findBestAlias ci cur aliases with
    | none => some cur
    | some (ak, atgt) =>
      let suffix := String.ofList (cur.toList.drop ak.toList.length)
      let replaced := atgt ++ suffix
      if replaced.toList.length >= MAX_PATH then none
      else
        match buildCanonFromRaw replaced with
        | none => none
        | some next => resolveAliasesAux ci aliases hops next

def resolveAliases (ci : Bool) (aliases : List (String × String)) (cur : String) : Option String :=
  resolveAliasesAux ci aliases MAX_ALIAS_HOPS cur

def galoisCanonicalize (raw : String) (aliases : List (String × String))
    (allowedPrefix : String) (ci : Bool) : Option String :=
  let rawChars := raw.toList
  if rawChars.isEmpty || rawChars.length >= MAX_PATH || rawChars.contains '\x00' then none
  else if !isCanonicalConfigPath allowedPrefix true then none
  else if !aliasesValid aliases ci then none
  else
    match decodeIter MAX_DECODE_PASS raw with
    | none => none
    | some decoded =>
      match buildCanonFromRaw decoded with
      | none => none
      | some canon0 =>
        match resolveAliases ci aliases canon0 with
        | none => none
        | some resolved =>
          match buildCanonSegs allowedPrefix with
          | none => none
          | some prefSegs =>
            let prefNorm := joinSegs prefSegs
            let prefChars := prefNorm.toList
            let plen := prefChars.length
            if plen >= MAX_PATH then none
            else
              let resChars := resolved.toList
              if resChars.length <= plen then none
              else if (resChars.take plen).map (asciiFold ci) != prefChars.map (asciiFold ci) then none
              else
                match resChars.drop plen with
                | ch :: tailChars =>
                  if ch == '/' then some (prefNorm ++ String.ofList ('/' :: tailChars))
                  else none
                | [] => none

def testAliases : List (String × String) := [
  ("/safe/tmp_link", "/prod/db"),
  ("/safe/ssl_link", "/etc/ssl"),
  ("/safe/a",        "/safe/b"),
  ("/safe/a/secret", "/etc/passwd"),
  ("/safe/ok_link",  "/safe/reports/q4.json")
]

def testPrefix : String := "/safe/"

def stripTrailingCRLF (s : String) : String :=
  let rec stripRev : List Char → List Char
    | '\n' :: rest => stripRev rest
    | '\r' :: rest => stripRev rest
    | cs => cs
  String.ofList (stripRev s.toList.reverse).reverse

def splitFirstSpaceAux : List Char → List Char → Option (String × String)
  | [], _ => none
  | ' ' :: rest, acc => some (String.ofList acc.reverse, String.ofList rest)
  | c :: rest, acc => splitFirstSpaceAux rest (c :: acc)

def evalLine (rawLine : String) : Option String :=
  let line := stripTrailingCRLF rawLine
  if line.isEmpty then none
  else
    match splitFirstSpaceAux line.toList [] with
    | none => none
    | some (ciTok, rawPath) =>
      let ci := ciTok != "0" && ciTok != "false"
      match galoisCanonicalize rawPath testAliases testPrefix ci with
      | some canon => some s!"1 {canon}"
      | none       => some "0 -"

end SimplexBarrierPCCOracle

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut outBuf : Array String := #[]
  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    match SimplexBarrierPCCOracle.evalLine line with
    | some ans => outBuf := outBuf.push ans
    | none     => pure ()
  if !outBuf.isEmpty then
    stdout.putStr (String.intercalate "\n" outBuf.toList ++ "\n")
    stdout.flush
