module
public import Parisi.GibbsSpecification.Statements.Energy

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory
open scoped Classical

private theorem fintype_sum_congr {α : Type} (i j : Fintype α) (f : α → ℝ) :
    (@Finset.univ α i).sum f = (@Finset.univ α j).sum f := by
  rw [Subsingleton.elim i j]

private theorem finiteGibbsState_singleton_toReal {V : Type} [Fintype V]
    (ω : SpinGlass.Disorder V) (σ : SpinGlass.Config V) :
    ((SpinGlass.finiteGibbsState ω : Measure (SpinGlass.Config V)) {σ}).toReal =
      Real.exp (SpinGlass.finiteExponent ω σ) / SpinGlass.finitePartition ω := by
  have hmeas : MeasurableSet ({σ} : Set (SpinGlass.Config V)) := measurableSet_singleton σ
  have hint : ∫ τ, ({σ} : Set (SpinGlass.Config V)).indicator (fun _ => (1 : ℝ)) τ
      ∂(SpinGlass.finiteGibbsState ω : Measure (SpinGlass.Config V)) =
      ((SpinGlass.finiteGibbsState ω : Measure (SpinGlass.Config V)) {σ}).toReal :=
    integral_indicator_one hmeas
  have hsum : (∑ τ : SpinGlass.Config V, Real.exp (SpinGlass.finiteExponent ω τ) *
      ({σ} : Set (SpinGlass.Config V)).indicator (fun _ => (1 : ℝ)) τ) =
      Real.exp (SpinGlass.finiteExponent ω σ) := by
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ
      simp [hτ]
    · intro h
      exact absurd (Finset.mem_univ σ) h
  rw [← hint, SpinGlass.integral_finiteGibbsState]
  simp only [SpinGlass.finiteGibbsMean, hsum]

private theorem singleton_mass_of_kernel (hs : Parisi.Contracts.SpinKernelStatement)
    {V : Type} [Fintype V] [DecidableEq V] (H : Parisi.Spin V → ℝ) (σ : Parisi.Spin V) :
    (Parisi.boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / Parisi.partition H :=
  (hs.1 V H).2.2.1 σ

private theorem finitePartition_eq_partition {V : Type} [Fintype V] [DecidableEq V]
    (ω : SpinGlass.Disorder V) (H : Parisi.Spin V → ℝ)
    (hE : ∀ σ : SpinGlass.Config V, SpinGlass.finiteExponent ω σ = H σ) :
    SpinGlass.finitePartition ω = Parisi.partition H := by
  unfold SpinGlass.finitePartition Parisi.partition
  exact (fintype_sum_congr _ _ _).trans (Finset.sum_congr rfl fun σ _ => by rw [hE σ])

private theorem finiteGibbsState_singleton_eq_boltzmann (hs : Parisi.Contracts.SpinKernelStatement)
    {V : Type} [Fintype V] [DecidableEq V] (ω : SpinGlass.Disorder V) (H : Parisi.Spin V → ℝ)
    (hE : ∀ σ : SpinGlass.Config V, SpinGlass.finiteExponent ω σ = H σ)
    (σ : SpinGlass.Config V) :
    ((SpinGlass.finiteGibbsState ω : Measure (SpinGlass.Config V)) {σ}).toReal =
      (Parisi.boltzmann H).toMeasure.real {σ} := by
  rw [finiteGibbsState_singleton_toReal, singleton_mass_of_kernel hs H σ, hE σ,
    finitePartition_eq_partition ω H hE]

private theorem prob_measure_ne_top {X : Type} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    (s : Set X) : (μ : Measure X) s ≠ ⊤ := by
  have : IsProbabilityMeasure (μ : Measure X) := μ.2
  exact measure_ne_top _ _

public theorem GSFiniteMass : Parisi.GSFiniteMassStatement := by
  intro hs hE p d n hn ω
  apply Subtype.ext
  apply Measure.ext_of_singleton
  intro σ
  refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp ?_
  · exact prob_measure_ne_top _ _
  · exact prob_measure_ne_top _ _
  · exact finiteGibbsState_singleton_eq_boltzmann hs (Parisi.gsPad p (Parisi.gsTorusStep d n) ω)
      (Parisi.energy p ω) (fun τ => hE p d n hn ω τ) σ

end Parisi.GibbsSpecification.Proofs
