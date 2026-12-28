module
public import Parisi.AuxKernel.Statements.Fields

namespace Parisi.AuxKernel.Proofs

private theorem stack_lin {d : Parisi.Dim} {L : Parisi.Side} (b : Parisi.Spatial.Vec d L)
    (z : Parisi.Spatial.Path d L) :
    (∑ i, Parisi.Local.lin b (z i)) =
      Parisi.Local.lin (fun j : Fin (Parisi.Spatial.depth d) × Parisi.Torus d L => b j.2)
        (fun j => z j.1 j.2) := by
  unfold Parisi.Local.lin
  simp only [Fintype.sum_prod_type]

private theorem stack_sqNorm {d : Parisi.Dim} {L : Parisi.Side} (b : Parisi.Spatial.Vec d L) :
    Parisi.Local.sqNorm (fun j : Fin (Parisi.Spatial.depth d) × Parisi.Torus d L => b j.2) =
      (Parisi.Spatial.depth d : ℝ) * Parisi.Local.sqNorm b := by
  unfold Parisi.Local.sqNorm
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

public theorem AKStackRow : Parisi.AKStackRowStatement := by
  intro d L b
  dsimp only
  exact ⟨fun z => stack_lin b z, stack_sqNorm b⟩

end Parisi.AuxKernel.Proofs
