module
public import Parisi.CorrelationAlgebra.Statements.Finite

namespace Parisi.CorrelationAlgebra.Proofs

private theorem corrAlgAvg_singleton_eq {V : Type} (F H : V → V → ℝ) (x : V)
    (h : Parisi.corrAlgAvg {x} F = Parisi.corrAlgAvg {x} H) : F x x = H x x := by
  simpa [Parisi.corrAlgAvg] using h

private theorem corrAlgAvg_pair_eq {V : Type} [DecidableEq V] (F H : V → V → ℝ) (x y : V)
    (hxy : x ≠ y)
    (hF : ∀ i j, F i j = F j i) (hH : ∀ i j, H i j = H j i)
    (hdx : F x x = H x x) (hdy : F y y = H y y)
    (h : Parisi.corrAlgAvg {x, y} F = Parisi.corrAlgAvg {x, y} H) : F x y = H x y := by
  have hc : ((2 : ℕ) : ℝ) ^ 2 ≠ 0 := by norm_num
  unfold Parisi.corrAlgAvg at h
  simp only [Finset.sum_pair hxy, Finset.card_pair hxy] at h
  have h' := (div_left_inj' hc).mp h
  have h1 := hF x y
  have h2 := hH x y
  have h3 := hH y x
  linarith

public theorem corrAlgPolarize : Parisi.corrAlgPolarizeStatement := by
  classical
  unfold Parisi.corrAlgPolarizeStatement
  intro V F H hF hH hB x y
  by_cases hxy : x = y
  · subst hxy
    exact corrAlgAvg_singleton_eq F H x (hB {x})
  · have hdx := corrAlgAvg_singleton_eq F H x (hB {x})
    have hdy := corrAlgAvg_singleton_eq F H y (hB {y})
    exact corrAlgAvg_pair_eq F H x y hxy hF hH hdx hdy (hB {x, y})

end Parisi.CorrelationAlgebra.Proofs
