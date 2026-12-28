module
public import Parisi.Permutations.Statements.Gibbs

namespace Parisi.Permutations.Proofs

open MeasureTheory

private lemma abs_sign_eq_one (s : Bool) : |Parisi.sign s| = 1 := by
  cases s <;> simp [Parisi.sign]

private lemma sign_mul_self_eq_one (s : Bool) : Parisi.sign s * Parisi.sign s = 1 := by
  cases s <;> simp [Parisi.sign]

private lemma abs_sign_mul_le_one {V : Type} (σ : Parisi.Spin V) (i j : V) :
    |Parisi.sign (σ i) * Parisi.sign (σ j)| ≤ 1 := by
  rw [abs_mul, abs_sign_eq_one, abs_sign_eq_one]
  norm_num

private lemma integrable_pair {V : Type} [Fintype V] (i j : V)
    (G : Parisi.Law (Parisi.Spin V)) :
    Integrable (fun σ : Parisi.Spin V => Parisi.sign (σ i) * Parisi.sign (σ j))
      G.toMeasure :=
  Integrable.of_finite

private lemma twoPoint_comm {V : Type} (G : Parisi.Law (Parisi.Spin V)) (i j : V) :
    Parisi.twoPoint G i j = Parisi.twoPoint G j i := by
  unfold Parisi.twoPoint
  exact integral_congr_ae (Filter.Eventually.of_forall fun σ => mul_comm _ _)

private lemma twoPoint_self {V : Type} (G : Parisi.Law (Parisi.Spin V)) (i : V) :
    Parisi.twoPoint G i i = 1 := by
  unfold Parisi.twoPoint
  simp only [sign_mul_self_eq_one]
  simp

private lemma twoPoint_abs_le_one {V : Type} (G : Parisi.Law (Parisi.Spin V)) (i j : V) :
    |Parisi.twoPoint G i j| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const
    (μ := G.toMeasure)
    (f := fun σ : Parisi.Spin V => Parisi.sign (σ i) * Parisi.sign (σ j))
    (C := 1)
    (Filter.Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs]
      exact abs_sign_mul_le_one σ i j)
  unfold Parisi.twoPoint
  rw [Real.norm_eq_abs] at h
  simpa using h

public theorem PermPairTest : Parisi.PermPairTestStatement := by
  intro V _ i j G
  refine ⟨integrable_pair i j G, twoPoint_comm G i j, twoPoint_self G i, ?_⟩
  exact (sq_le_one_iff_abs_le_one _).2 (twoPoint_abs_le_one G i j)

end Parisi.Permutations.Proofs
