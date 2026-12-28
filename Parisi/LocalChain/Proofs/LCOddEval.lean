module
public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

private theorem LCOddEval_mass (d : Parisi.Dim) (L : Parisi.Side)
    (a : Parisi.Spatial.Atom d L) (r : Parisi.Torus d L)
    (P Q : Parisi.Torus d L → Parisi.Torus d L) :
    (Parisi.LCOddQuartet a r P Q).mass = 1 := by
  simp only [Parisi.LCOddQuartet, Parisi.LCOddTermAt, Parisi.Spatial.Form.mass,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_div, abs_neg]
  norm_num

private theorem LCOddEval_value (d : Parisi.Dim) (L : Parisi.Side)
    (a : Parisi.Spatial.Atom d L) (r : Parisi.Torus d L)
    (P Q : Parisi.Torus d L → Parisi.Torus d L)
    (σ : Parisi.Spatial.Config d L) (y : Parisi.Torus d L) :
    (Parisi.LCOddQuartet a r P Q).value σ y =
      Parisi.LCOddValue a r P Q (Parisi.Spatial.move σ y) := by
  simp only [Parisi.LCOddQuartet, Parisi.LCOddTermAt, Parisi.LCOddValue,
    Parisi.Spatial.Form.value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

public theorem LCOddEval : Parisi.LCOddEvalStatement := by
  intro d L a r P Q
  exact ⟨LCOddEval_mass d L a r P Q, fun σ y => LCOddEval_value d L a r P Q σ y⟩

public theorem _root_.Parisi.LCOddEval : Parisi.LCOddEvalStatement :=
  Parisi.LocalChain.Proofs.LCOddEval

end Parisi.LocalChain.Proofs
