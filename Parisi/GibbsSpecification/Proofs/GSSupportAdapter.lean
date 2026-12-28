module
public import Parisi.GibbsSpecification.Statements.Support
public import Parisi.Vendor.Volume.SpinGlassOrder.PeriodicDLR

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory Filter Set
open scoped Classical

private theorem measurableSet_cylinder_spin {V : Type} (A : Finset V) (s : Parisi.Spin A) :
    MeasurableSet (Parisi.cylinder A s) := by
  have h : Parisi.cylinder A s =
      ⋂ i : A, (fun σ : Parisi.Spin V => σ i.1) ⁻¹' {s i} := by
    ext σ
    simp [Parisi.cylinder]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurable_pi_apply i.1 (measurableSet_singleton (s i))

private theorem integral_gibbsUpdate_indicator {α : Type}
    [MeasurableSingletonClass (SpinGlass.Config α)] (Λ : Finset α) (ω : SpinGlass.Disorder α)
    (ζ : SpinGlass.Config α) (U : Set (SpinGlass.Config α)) :
    (∫ σ, U.indicator (fun _ => (1 : ℝ)) σ ∂(SpinGlass.gibbsUpdate Λ ω ζ :
        Measure (SpinGlass.Config α))) =
      (∑ s : SpinGlass.Config Λ, U.indicator (fun _ => (1 : ℝ)) (SpinGlass.resample Λ s ζ) *
        Real.exp (SpinGlass.localExponent Λ ω (SpinGlass.resample Λ s ζ))) /
      (∑ s : SpinGlass.Config Λ, Real.exp (SpinGlass.localExponent Λ ω (SpinGlass.resample Λ s ζ))) := by
  rw [SpinGlass.gibbsUpdate_integral]
  congr 1
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

private theorem fullResidual_zero_of_isGibbs {n : ℕ} (Λ : Finset (SpinGlass.Lattice n))
    (q : SpinGlass.DisorderState n) (U : Set (SpinGlass.Config (SpinGlass.Lattice n)))
    (hU : MeasurableSet U) (h : SpinGlass.IsGibbs q.1 q.2) :
    SpinGlass.fullResidual Λ (U.indicator (fun _ => (1 : ℝ))) q = 0 := by
  have hG := h.2 Λ U hU
  have hInd : ∀ m : Measure (SpinGlass.Config (SpinGlass.Lattice n)),
      (∫ σ, U.indicator (fun _ => (1 : ℝ)) σ ∂m) = (m U).toReal :=
    fun m => integral_indicator_one hU
  unfold SpinGlass.fullResidual
  simp only [integral_gibbsUpdate_indicator]
  rw [hInd, hG, sub_self, abs_zero]

private theorem isGibbs_of_inserted {d : Dim} (p : Parisi.Parameters) (z : Parisi.Joint d)
    (hz : SpinGlass.IsGibbs (Parisi.gsInsert p d z).1 (Parisi.gsInsert p d z).2)
    (hR : Parisi.GSResidualStatement) : Parisi.IsGibbs p z := by
  intro A s D hD hExt
  have hres := hR p d A s D hD hExt z
  have hU : MeasurableSet (Parisi.cylinder A s ∩ D) :=
    (measurableSet_cylinder_spin A s).inter hD
  have hzero : SpinGlass.fullResidual A (Parisi.gsProbe A s D) (Parisi.gsInsert p d z) = 0 :=
    fullResidual_zero_of_isGibbs (n := d.val) A (Parisi.gsInsert p d z)
      (Parisi.cylinder A s ∩ D) hU hz
  rw [hzero] at hres
  have h0 := abs_eq_zero.mp hres.symm
  unfold Parisi.Main.DLRResidual at h0
  exact sub_eq_zero.mp h0

public theorem GSSupportAdapter : Parisi.GSSupportAdapterStatement := by
  intro hA hJ hL _ hR p d P
  have hadm := hA d
  have hMeas : Measurable (Parisi.gsInsert p d) := (hJ p d).2.2
  have hLim := hL p d P
  have hAe := SpinGlass.periodicLimit_gibbs_support hadm.1 hadm.2.1 p.ht.le hLim
  have hAe' : ∀ᵐ z ∂P.val.toMeasure,
      SpinGlass.IsGibbs (Parisi.gsInsert p d z).1 (Parisi.gsInsert p d z).2 :=
    ae_of_ae_map hMeas.aemeasurable hAe
  filter_upwards [hAe'] with z hz
  exact isGibbs_of_inserted p z hz hR

end Parisi.GibbsSpecification.Proofs
