module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

private theorem nfMissingCalc_congr {V : Type} [Fintype V] (α : ℝ)
    (g h : Finset V → ℝ) (hgh : ∀ s : Finset V, s.Nonempty → g s = h s) :
    Parisi.Local.distinguished α g = Parisi.Local.distinguished α h := by
  unfold Parisi.Local.distinguished
  refine Finset.sum_congr rfl ?_
  intro s _
  split_ifs with hs
  · rw [hgh s hs]
  · rfl

private theorem nfMissingCalc_affine {V : Type} [Fintype V] (α a b : ℝ)
    (f : Finset V → ℝ) :
    Parisi.Local.distinguished α (fun s => a - b * f s) =
      a * Parisi.Local.distinguished α (fun _ : Finset V => (1 : ℝ)) -
        b * Parisi.Local.distinguished α f := by
  unfold Parisi.Local.distinguished
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro s _
  split_ifs
  · ring
  · ring

public theorem nfMissingCalc : Parisi.nfMissingCalcStatement := by
  intro V _ _ α f hα h1 h2 h3
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hNe : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hN
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hfun :
      Parisi.Local.distinguished α (fun s : Finset V => 1 - Parisi.nfFraction s) =
        Parisi.Local.distinguished α
          (fun s : Finset V => (1 - 1 / (Fintype.card V : ℝ)) -
            (α / (Fintype.card V : ℝ)) * f s) := by
    apply nfMissingCalc_congr
    intro s hs
    unfold Parisi.nfFraction
    rw [h3 s hs]
    field_simp
    ring
  rw [hfun, nfMissingCalc_affine α (1 - 1 / (Fintype.card V : ℝ)) (α / (Fintype.card V : ℝ)) f,
    h1, h2]
  field_simp

end Parisi.NearFull.Proofs
