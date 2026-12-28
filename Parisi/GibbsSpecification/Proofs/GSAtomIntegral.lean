module
public import Parisi.GibbsSpecification.Statements.Continuity

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory Set
open Parisi

variable {d : Dim}

private lemma cylinder_measurableSet (S : Finset (Lattice d)) (b : Spin S) :
    MeasurableSet (cylinder S b) := by
  have h : cylinder S b = ⋂ i : S, (fun σ : Spin (Lattice d) => σ i) ⁻¹' {b i} := by
    ext σ
    simp [cylinder]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply (i : Lattice d)) (measurableSet_singleton (b i))

private lemma fill_agree (S : Finset (Lattice d)) (b : Spin S) {σ : Spin (Lattice d)}
    (hσ : σ ∈ cylinder S b) : ∀ x ∈ S, σ x = gsFill S b x := by
  have h : ∀ i : S, σ i = b i := hσ
  intro x hx
  show σ x = if hx' : x ∈ S then b ⟨x, hx'⟩ else true
  simpa [hx] using h ⟨x, hx⟩

private lemma cyl_eq_restrict {S : Finset (Lattice d)} {b : Spin S} {σ : Spin (Lattice d)}
    (hσ : σ ∈ cylinder S b) : b = fun i : S => σ i := by
  have h : ∀ i : S, σ i = b i := hσ
  funext i
  exact (h i).symm

private lemma pointwise_sum (S : Finset (Lattice d)) (f : Spin (Lattice d) → ℝ)
    (hf : ∀ σ τ, (∀ x ∈ S, σ x = τ x) → f σ = f τ) (σ : Spin (Lattice d)) :
    f σ = ∑ b : Spin S, (cylinder S b).indicator (fun _ => f (gsFill S b)) σ := by
  have hself : σ ∈ cylinder S (fun i : S => σ i) := by
    simp [cylinder]
  rw [Finset.sum_eq_single (fun i : S => σ i)]
  · show f σ = (cylinder S (fun i : S => σ i)).indicator
      (fun _ => f (gsFill S (fun i : S => σ i))) σ
    rw [Set.indicator_of_mem hself]
    exact hf σ _ (fill_agree S _ hself)
  · intro b _ hb
    show (cylinder S b).indicator (fun _ => f (gsFill S b)) σ = 0
    have hn : σ ∉ cylinder S b := fun hmem => hb (cyl_eq_restrict hmem)
    rw [Set.indicator_of_notMem hn]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma piece_integral (μ : Measure (Spin (Lattice d))) {C D : Set (Spin (Lattice d))}
    (hC : MeasurableSet C) (c : ℝ) :
    ∫ σ in D, C.indicator (fun _ => c) σ ∂μ = c * μ.real (D ∩ C) := by
  have hr : (μ.restrict D).real C = μ.real (D ∩ C) := by
    show ((μ.restrict D) C).toReal = (μ (D ∩ C)).toReal
    rw [Measure.restrict_apply hC, Set.inter_comm]
  rw [integral_indicator hC, setIntegral_const, hr, smul_eq_mul, mul_comm]

public theorem GSAtomIntegral : Parisi.GSAtomIntegralStatement := by
  unfold Parisi.GSAtomIntegralStatement
  intro _ d S f hf G D _
  have hint : (∫ σ in D, f σ ∂G.toMeasure) =
      ∫ σ in D, ∑ b : Spin S, (cylinder S b).indicator (fun _ => f (gsFill S b)) σ
        ∂G.toMeasure := by
    congr 1
    funext σ
    exact pointwise_sum S f hf σ
  have hint_b : ∀ b : Spin S,
      Integrable ((cylinder S b).indicator (fun _ => f (gsFill S b))) (G.toMeasure.restrict D) :=
    fun b => ((integrable_const (f (gsFill S b))).indicator
      (cylinder_measurableSet S b)).mono_measure Measure.restrict_le_self
  rw [hint, integral_finsetSum _ (fun b _ => hint_b b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact piece_integral G.toMeasure (cylinder_measurableSet S b) (f (gsFill S b))

end Parisi.GibbsSpecification.Proofs
