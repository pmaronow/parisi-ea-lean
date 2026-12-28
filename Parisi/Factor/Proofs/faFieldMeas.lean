module
public import Parisi.Factor.Statements.Observables

namespace Parisi.Factor.Proofs

open MeasureTheory

private lemma faBond_measurable_aux {V : Type} [Fintype V] [DecidableEq V] (i j : V) :
    Measurable (fun x : Noise V => faBond x i j) := by
  by_cases h : j ≠ i
  · have e : (fun x : Noise V => faBond x i j) =
        fun x : Noise V => x (Sum.inr ⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using Ne.symm h⟩) := by
      funext x
      simp [faBond, h]
    rw [e]
    exact measurable_pi_apply _
  · have e : (fun x : Noise V => faBond x i j) = fun _ => (0 : ℝ) := by
      funext x
      simp [faBond, h]
    rw [e]
    exact measurable_const

private lemma faY_measurable_aux {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (i : V) :
    Measurable (fun x : Noise V => faY p K x i) := by
  simp only [faY]
  exact Finset.measurable_sum _ (fun j _ => (faBond_measurable_aux i j).const_mul _)

private lemma pair_dist_aux (M : ℝ) (hM : 0 ≤ M) (φ : ℝ → ℝ → ℂ)
    (hφ : ∀ a b c d, ‖φ a b - φ c d‖ ≤ M * (|a-c| + |b-d|))
    (a b c d : ℝ) :
    dist (φ a b) (φ c d) ≤ (2 * M) * dist ((a, b) : ℝ × ℝ) ((c, d) : ℝ × ℝ) := by
  rw [dist_eq_norm]
  refine (hφ a b c d).trans ?_
  have hmax : dist ((a, b) : ℝ × ℝ) ((c, d) : ℝ × ℝ) = max |a-c| |b-d| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [hmax]
  have h2 : |a-c| ≤ max |a-c| |b-d| := le_max_left _ _
  have h3 : |b-d| ≤ max |a-c| |b-d| := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left h2 hM, mul_le_mul_of_nonneg_left h3 hM]

public theorem faFieldMeas : Parisi.faFieldMeasStatement := by
  intro V _ _ p K i M φ hM hφ
  have hlip : LipschitzWith (Real.toNNReal (2 * M)) (fun q : ℝ × ℝ => φ q.1 q.2) := by
    apply LipschitzWith.of_dist_le_mul
    rw [Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 * M)]
    intro x y
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    exact pair_dist_aux M hM φ hφ a b c d
  have hpair : Measurable (fun x : Noise V => (Real.sqrt p.γ * x (Sum.inl i), faY p K x i)) :=
    Measurable.prodMk ((measurable_pi_apply (Sum.inl i)).const_mul _) (faY_measurable_aux p K i)
  exact hlip.continuous.measurable.comp hpair

end Parisi.Factor.Proofs
