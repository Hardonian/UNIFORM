import Lean

open Lean

def field (j : Json) (key : String) : Except String Json := j.getObjVal? key

def rational (j : Json) : Except String Rat := do
  let some n := (← (← field j "num").getStr?).toInt? | throw "numerator"
  let some d := (← (← field j "den").getStr?).toNat? | throw "denominator"
  if d == 0 then throw "zero denominator"
  return (n : Rat) / (d : Rat)

-- Descending coefficient order. Each elimination removes the leading term.
def remainder (p q : List Rat) : List Rat := Id.run do
  let mut r := p
  for _ in [:p.length] do
    if r.length < q.length then break
    let c := r.head! / q.head!
    let aligned := q ++ List.replicate (r.length - q.length) 0
    r := (List.zipWith (fun a b => a - c * b) r aligned).dropWhile (· == 0)
  return r

def variations (chain : List (List Rat)) (x : Rat) : Nat := Id.run do
  let mut last : Rat := 0
  let mut count := 0
  for p in chain do
    let v := p.foldl (fun a b => a * x + b) 0
    if v != 0 then
      if last * v < 0 then count := count + 1
      last := v
  return count

def uniqueRoot (cs : Array Rat) (lo hi : Rat) : Bool := Id.run do
  let mut p := cs.toList.reverse
  if p.length < 2 || p.length > 65 || p.head! == 0 then return false
  let mut q := (p.zipIdx.map fun (a,i) => a * (p.length - i - 1 : Nat)).dropLast
  let mut chain := [q, p]
  for _ in [:cs.size] do
    if q.length == 1 then
      return variations chain lo == variations chain hi + 1
    let next := (remainder p q).map (fun a => -a)
    if next.isEmpty then return false
    chain := next :: chain
    p := q
    q := next
  return false

partial def checkValues (j : Json) : Except String Unit := do
  match j with
  | .arr xs => for x in xs do checkValues x
  | .obj fields =>
    if fields.get? "kind" == some (.str "rational") then
      discard <| rational j
    if fields.get? "kind" == some (.str "algebraic_sturm") then
      let cs ← (← (← field j "poly_coeffs").getArr?).mapM rational
      let bounds ← (← (← field j "interval").getArr?).mapM rational
      let eval := fun x => cs.foldr (fun a b => a + x * b) 0
      if bounds.size != 2 then throw "interval"
      let l := bounds[0]!
      let h := bounds[1]!
      unless l < h && eval l * eval h < 0 && uniqueRoot cs l h do throw "root bracket"
    for (_, x) in fields.toList do checkValues x
  | _ => pure ()

-- Closed release set. Every field must agree with the independently reviewed snapshot.
def verify (refs : Array Json) (raw : String) : Except String String := do
  if raw.utf8ByteSize > 1048576 then throw "size limit"
  let j ← Json.parse raw
  unless (← field j "schema_version") == .str "uniform-cert-v1" do throw "schema"
  let id ← (← field j "certificate_id").getStr?
  unless refs.any (fun x => x.compress == j.compress) do throw "unreviewed receipt"
  checkValues j
  let r ← field j "max_unilateral_regret"
  if r != .null then
    let q ← rational r
    unless 0 ≤ q && q ≤ (← rational (← field j "epsilon")) do throw "regret"
  return id

def main (args : List String) : IO UInt32 := do
  let .ok refs := (Json.parse (include_str "../Reviewed.json") >>= Json.getArr?)
    | throw <| IO.userError "invalid release catalog"
  if args.isEmpty then return 2
  for path in args do
    match verify refs (← IO.FS.readFile path) with
    | .ok id => IO.println s!"PASS {id}"
    | .error msg =>
      IO.eprintln s!"FAIL {path}: {msg}"
      return 1
  return 0
