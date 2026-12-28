module
public import Parisi.Permutations.Statements.Gibbs
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

namespace Parisi.Permutations.Proofs

open MeasureTheory

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma boltzmann_toMeasure_singleton (H : Parisi.Spin V → ℝ) (σ : Parisi.Spin V) :
    (Parisi.boltzmann H).toMeasure {σ} =
      ENNReal.ofReal (Real.exp (H σ) / ∑ τ, Real.exp (H τ)) := by
  unfold Parisi.boltzmann
  exact (PMF.toMeasure_apply_singleton _ σ (measurableSet_singleton σ)).trans rfl

private lemma boltzmann_real_singleton (H : Parisi.Spin V → ℝ) (σ : Parisi.Spin V) :
    (Parisi.boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / ∑ τ, Real.exp (H τ) := by
  rw [measureReal_def, boltzmann_toMeasure_singleton,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun τ _ => (Real.exp_pos _).le))]

private lemma twoPoint_boltzmann (H : Parisi.Spin V → ℝ) (i j : V) :
    Parisi.twoPoint (Parisi.boltzmann H) i j =
      ∑ σ, (Real.exp (H σ) / ∑ τ, Real.exp (H τ)) * (Parisi.sign (σ i) * Parisi.sign (σ j)) := by
  have hint : Integrable (fun σ : Parisi.Spin V => Parisi.sign (σ i) * Parisi.sign (σ j))
      (Parisi.boltzmann H).toMeasure := Integrable.of_finite
  unfold Parisi.twoPoint
  rw [integral_fintype hint]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_eq_mul, boltzmann_real_singleton]

omit [Fintype V] [DecidableEq V] in

private lemma edgeSign_eq (e : Parisi.Edge V) (i j : V) (he : e.val = Sym2.mk i j)
    (σ : Parisi.Spin V) :
    Parisi.edgeSign σ e = Parisi.sign (σ i) * Parisi.sign (σ j) := by
  unfold Parisi.edgeSign
  rw [he, Sym2.lift_mk]

public theorem PermSpinSum : Parisi.PermSpinSumStatement := by
  intro p V _ _ K z e i j he
  have hreal : (Parisi.profileKernel p K).realized z =
      Parisi.boltzmann (Parisi.amplitudeEnergy (Parisi.amplitudes p K) z) := rfl
  rw [hreal, twoPoint_boltzmann]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [edgeSign_eq e i j he σ]
  unfold Parisi.Local.spinWeight Parisi.partition
  rfl

end Parisi.Permutations.Proofs
