module
public import Parisi.PinLikelihood.Statements.Moments
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory

private lemma plSite_continuous (g v : ℝ) :
    Continuous (fun q : ℝ × ℝ => Parisi.plSite g v q.1 q.2) := by
  unfold Parisi.plSite
  fun_prop

private lemma plSite_nonneg (g v h y : ℝ) : 0 ≤ Parisi.plSite g v h y := by
  unfold Parisi.plSite
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

private lemma measurable_twin_pair {V : Type} (y : V) :
    Measurable (fun w : V ⊕ V → ℝ => (w (.inl y), w (.inr y))) :=
  Measurable.prodMk (measurable_pi_apply (Sum.inl y)) (measurable_pi_apply (Sum.inr y))

private lemma measurable_site_twin (g v : ℝ) {V : Type} (y : V) :
    Measurable (fun w : V ⊕ V → ℝ => Parisi.plSite g v (w (.inl y)) (w (.inr y))) := by
  have hsite : Measurable (fun r : ℝ × ℝ => Parisi.plSite g v r.1 r.2) :=
    (plSite_continuous g v).measurable
  have h := hsite.comp (measurable_twin_pair y)
  exact h

private lemma measurable_rpow_const {α : Type} [MeasurableSpace α] (f : α → ℝ) (q : ℝ)
    (hf : Measurable f) : Measurable (fun x => Real.rpow (f x) q) :=
  hf.pow_const q

private lemma measurable_finite_prod {V : Type} {α : Type} [MeasurableSpace α] [Fintype V]
    (f : V → α → ℝ) (hf : ∀ y, Measurable (f y)) :
    Measurable (fun a => ∏ y, f y a) :=
  Finset.measurable_prod Finset.univ (fun y _ => hf y)

public theorem plObserveEval : Parisi.plObserveEvalStatement := by
  intro H1 _H2 H3 H4 p d L B q
  refine ⟨?_, ?_⟩
  · unfold Parisi.plObserve
    exact measurable_finite_prod
      (fun (y : Parisi.Torus d L) (w : Parisi.plTwin (Parisi.Torus d L) → ℝ) =>
        Real.rpow (Parisi.plSite p.γ (Parisi.plV p B y) (w (.inl y)) (w (.inr y))) q)
      (fun y => measurable_rpow_const _ q (measurable_site_twin _ _ y))
  funext z
  show Real.rpow (Parisi.Spatial.likelihood p B z) q =
    Parisi.plObserve p B q (Parisi.plJoint p B z)
  have hnn : ∀ y : Parisi.Torus d L,
      0 ≤ Parisi.plSite p.γ (Parisi.plV p B y) (z (.inl y)) (Parisi.plShift p B y z) :=
    fun y => plSite_nonneg _ _ _ _
  have hprod := H1 (Parisi.Torus d L)
    (fun y => Parisi.plSite p.γ (Parisi.plV p B y) (z (.inl y)) (Parisi.plShift p B y z))
    hnn q
  rw [H4 H3 p d L B z, hprod]
  simp only [Parisi.plObserve, Parisi.plJoint, Sum.elim_inl, Sum.elim_inr]

end Parisi.PinLikelihood.Proofs
