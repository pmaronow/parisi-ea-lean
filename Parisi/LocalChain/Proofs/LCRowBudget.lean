module
public import Parisi.LocalChain.Statements.Rows

namespace Parisi.LocalChain.Proofs

private lemma torusK_eq_zero_of_dist_ne {d : Dim} {L : Side} {x y : Torus d L}
    (h : torusDist x y ≠ 1) : torusK d L x y = 0 := by
  simp [torusK, h]

private lemma torusK_row_sum (hT : Parisi.Contracts.TorusProfileStatement)
    (d : Dim) (L : Side) (x : Torus d L) :
    ∑ y, torusK d L x y = 1 := by
  obtain ⟨-, -, hrow, -⟩ := hT ⟨1, 1, one_pos, one_pos⟩ d L
  obtain ⟨h1, -⟩ := hrow x
  exact h1

public theorem LCRowBudget : Parisi.LCRowBudgetStatement := by
  intro hC hK hG hT d L s
  have hmaj : ∀ z, |lcRowCoeff s z| ≤ torusK d L 0 z + torusK d L s z :=
    ((hC hK) s).2.2
  have hrow0 : ∑ z, torusK d L 0 z = 1 := torusK_row_sum hT d L 0
  have hrows : ∑ z, torusK d L s z = 1 := torusK_row_sum hT d L s
  have hmass : ∑ z, |lcRowCoeff s z| ≤ 2 :=
    calc ∑ z, |lcRowCoeff s z|
        ≤ ∑ z, (torusK d L 0 z + torusK d L s z) := Finset.sum_le_sum (fun z _ => hmaj z)
      _ = (∑ z, torusK d L 0 z) + ∑ z, torusK d L s z := Finset.sum_add_distrib
      _ = 2 := by linarith
  refine ⟨hmass, ?_⟩
  intro z hz
  have hcases : torusDist (0 : Torus d L) z = 1 ∨ torusDist s z = 1 := by
    by_contra hcon
    rw [not_or] at hcon
    apply hz
    have h0 := torusK_eq_zero_of_dist_ne hcon.1
    have hs := torusK_eq_zero_of_dist_ne hcon.2
    have h := hmaj z
    rw [h0, hs, add_zero] at h
    exact abs_nonpos_iff.mp h
  have hTri : ∀ x y w : Torus d L, torusDist x w ≤ torusDist x y + torusDist y w := by
    obtain ⟨hGeo, -⟩ := (hG d).2.2 L
    obtain ⟨-, -, htri, -⟩ := hGeo
    exact htri
  show torusDist (0 : Torus d L) z ≤ torusDist (0 : Torus d L) s + 1
  rcases hcases with h | h
  · omega
  · have := hTri 0 s z
    omega

end Parisi.LocalChain.Proofs

public theorem Parisi.LCRowBudget : Parisi.LCRowBudgetStatement :=
  Parisi.LocalChain.Proofs.LCRowBudget
