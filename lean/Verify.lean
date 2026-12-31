import Lean

open Lean

def field (j : Json) (key : String) : Except String Json := j.getObjVal? key

def rational (j : Json) : Except String Rat := do
  let some n := (← (← field j "num").getStr?).toInt? | throw "numerator"
  let some d := (← (← field j "den").getStr?).toNat? | throw "denominator"
  if d == 0 then throw "zero denominator"
  return (n : Rat) / (d : Rat)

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
      unless l < h && eval l * eval h < 0 do throw "root bracket"
    for (_, x) in fields.toList do checkValues x
  | _ => pure ()

-- Closed release set. Every field must agree with the independently reviewed snapshot.
def verify (refs : Array Json) (raw : String) : Except String String := do
  let j ← Json.parse raw
  unless (← field j "schema_version") == .str "uniform-cert-v1" do throw "schema"
  let id ← (← field j "certificate_id").getStr?
  checkValues j
  let r ← field j "max_unilateral_regret"
  if r != .null then
    let q ← rational r
    unless 0 ≤ q && q ≤ (← rational (← field j "epsilon")) do throw "regret"
  unless refs.any (fun x => x.compress == j.compress) do throw "unreviewed receipt"
  return id

def main (args : List String) : IO UInt32 := do
  let .ok refs := (Json.parse (include_str "Reviewed.json") >>= Json.getArr?)
    | throw <| IO.userError "invalid release catalog"
  if args.isEmpty then return 2
  for path in args do
    match verify refs (← IO.FS.readFile path) with
    | .ok id => IO.println s!"PASS {id}"
    | .error msg =>
      IO.eprintln s!"FAIL {path}: {msg}"
      return 1
  return 0
