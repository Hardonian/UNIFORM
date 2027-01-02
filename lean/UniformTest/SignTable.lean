import ProofWidgets.Component.HtmlDisplay

/-! Opt-in sign table for a Sturm chain, with coefficients in ascending order. -/

open ProofWidgets

def signTable (chain : List (List Rat)) (lo hi : Rat) : ProofWidgets.Html :=
  let sign (p : List Rat) (x : Rat) :=
    let v := p.foldr (fun a b => a + x * b) 0
    if v < 0 then "−" else if v > 0 then "+" else "0"
  let rows := chain.map fun p =>
    jsx%{<tr><td>{.text (toString p)}</td><td>{.text (sign p lo)}</td>
      <td>{.text (sign p hi)}</td></tr>}
  jsx%{<table><thead><tr><th>Polynomial</th><th>Left</th><th>Right</th></tr></thead>
    <tbody>{...rows.toArray}</tbody></table>}

#html signTable [[-2, 0, 1], [0, 2], [2]] 1 2
