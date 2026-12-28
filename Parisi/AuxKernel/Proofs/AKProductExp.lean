module
public import Parisi.AuxKernel.Statements.Moments

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory
open Cascade Spatial Contracts

variable {d : Dim} {L : Side}

private lemma exp_akH_split (p : Parameters) (K : Mat d L) (a : Vec d L) (w : Law (Leaves d))
    (z : AKGauss d L) (σ : Spin (Torus d L)) (α : Leaves d) :
    Real.exp (akH p K a w (z, (σ, α))) =
      Real.exp (profileEnergy p K z.1 σ) * Real.exp (twist a (leafField (w, z.2) α) σ) := by
  show Real.exp (profileEnergy p K z.1 σ + twist a (leafField (w, z.2) α) σ) = _
  rw [Real.exp_add]

private lemma inner_integrable (p : Parameters) (K : Mat d L) (a : Vec d L)
    (w : Law (Leaves d)) (z : AKGauss d L) (hz : AKLeafGood a (w, z.2))
    (σ : Spin (Torus d L)) :
    Integrable (fun α => Real.exp (akH p K a w (z, (σ, α)))) w.toMeasure := by
  simp only [exp_akH_split]
  exact (hz σ).1.const_mul _

private lemma product_aesm (p : Parameters) (K : Mat d L) (a : Vec d L)
    (w : Law (Leaves d)) (ν : Law (Spin (Torus d L))) (z : AKGauss d L) :
    AEStronglyMeasurable (fun s : Spin (Torus d L) × Leaves d => Real.exp (akH p K a w (z, s)))
      (ν.toMeasure.prod w.toMeasure) :=
  (measurable_of_countable _).aestronglyMeasurable

private lemma product_integrable (p : Parameters) (K : Mat d L) (a : Vec d L)
    (w : Law (Leaves d)) (ν : Law (Spin (Torus d L))) (z : AKGauss d L)
    (hz : AKLeafGood a (w, z.2)) :
    Integrable (fun s => Real.exp (akH p K a w (z, s))) (ν.toMeasure.prod w.toMeasure) := by
  rw [integrable_prod_iff (product_aesm p K a w ν z)]
  exact ⟨ae_of_all _ (fun σ => inner_integrable p K a w z hz σ), Integrable.of_finite⟩

private lemma akZ_eq (p : Parameters) (K : Mat d L) (a : Vec d L) (w : Law (Leaves d))
    (ν : Law (Spin (Torus d L))) (z : AKGauss d L) (hz : AKLeafGood a (w, z.2)) :
    akZ p K a w ν z = ∑ σ, ν.toMeasure.real {σ} *
      Real.exp ((auxSpin p K a).hamiltonian (z.1, w, z.2) σ) := by
  have hint := product_integrable p K a w ν z hz
  have h1 : akZ p K a w ν z =
      ∫ σ, ∫ α, Real.exp (akH p K a w (z, (σ, α))) ∂w.toMeasure ∂ν.toMeasure :=
    integral_prod _ hint
  have h2 : ∀ σ : Spin (Torus d L), ∫ α, Real.exp (akH p K a w (z, (σ, α))) ∂w.toMeasure =
      Real.exp (profileEnergy p K z.1 σ) * extra a (w, z.2) σ := by
    intro σ
    simp only [exp_akH_split]
    exact integral_const_mul _ _
  have hH : ∀ σ : Spin (Torus d L), (auxSpin p K a).hamiltonian (z.1, w, z.2) σ =
      profileEnergy p K z.1 σ + Real.log (extra a (w, z.2) σ) := fun σ => rfl
  have hi : Integrable (fun σ : Spin (Torus d L) =>
      Real.exp (profileEnergy p K z.1 σ) * extra a (w, z.2) σ) ν.toMeasure :=
    Integrable.of_finite
  rw [h1]
  simp only [h2]
  rw [integral_fintype hi]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [smul_eq_mul, hH σ, Real.exp_add, Real.exp_log (hz σ).2]

public theorem AKProductExp : Parisi.AKProductExpStatement := by
  intro p d L K a w ν z hz
  exact ⟨product_integrable p K a w ν z hz, akZ_eq p K a w ν z hz⟩

end Parisi.AuxKernel.Proofs
