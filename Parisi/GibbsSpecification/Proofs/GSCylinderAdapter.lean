module
public import Parisi.GibbsSpecification.Statements.Support
public import Parisi.Vendor.Volume.SpinGlassOrder.PeriodicDLR

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory Filter Set
open Parisi.Main

private theorem gsFixed_of_lift (p : Parameters) (d : Dim) (P : Periodic p d)
    (A B : Finset (Lattice d)) (s : Spin A) (t : Spin B)
    (hK : SpinGlass.IsKernel (gsK (gsLatticeStep d)))
    (hS : Summable (fun z => Real.sqrt (gsK (gsLatticeStep d) z)))
    (hL : SpinGlass.IsPeriodicLimit (gsK (gsLatticeStep d)) p.t p.γ
      (P.val.map (gsInsert p d)))
    (hmeas : Measurable (gsInsert p d))
    (hf : ∀ σ τ : Spin (Lattice d), (∀ x ∈ A ∪ B, σ x = τ x) →
      gsProbe A s (Parisi.cylinder B t) σ = gsProbe A s (Parisi.cylinder B t) τ)
    (hb : ∀ σ : Spin (Lattice d), |gsProbe A s (Parisi.cylinder B t) σ| ≤ 1)
    (hr : ∀ z : Joint d, SpinGlass.fullResidual A (gsProbe A s (Parisi.cylinder B t))
      (gsInsert p d z) = |DLRResidual p A s (Parisi.cylinder B t) z|) :
    ∀ᵐ z ∂P.val.toMeasure, DLRResidual p A s (Parisi.cylinder B t) z = 0 := by
  have hpush : ∀ᵐ q ∂(P.val.map (gsInsert p d)).toMeasure,
      SpinGlass.fullResidual A (gsProbe A s (Parisi.cylinder B t)) q = 0 :=
    SpinGlass.ae_fullResidual_eq_zero_periodic hK hS p.ht.le hL A (A ∪ B)
      (gsProbe A s (Parisi.cylinder B t)) hf hb
  have hpush' : ∀ᵐ q ∂(P.val.toMeasure.map (gsInsert p d)),
      SpinGlass.fullResidual A (gsProbe A s (Parisi.cylinder B t)) q = 0 := by
    simpa only [ProbabilityMeasure.toMeasure_map] using hpush
  have hpull : ∀ᵐ z ∂P.val.toMeasure,
      SpinGlass.fullResidual A (gsProbe A s (Parisi.cylinder B t)) (gsInsert p d z) = 0 :=
    ae_of_ae_map hmeas.aemeasurable hpush'
  filter_upwards [hpull] with z hz
  exact abs_eq_zero.mp ((hr z).symm.trans hz)

public theorem GSCylinderAdapter : Parisi.GSCylinderAdapterStatement := by
  unfold GSCylinderAdapterStatement GSFixedLimitStatement
  intro hA hm hl hc hp hr p d P A B s t hd
  have hcyl : MeasurableSet (Parisi.cylinder B t) := (hc d B t).isOpen.measurableSet
  have hext : gsExterior A (Parisi.cylinder B t) := (hp d A B s t hd).1
  exact gsFixed_of_lift p d P A B s t (hA d).1 (hA d).2.1 (hl p d P) (hm p d).2.2
    (hp d A B s t hd).2.1 (hp d A B s t hd).2.2
    (hr p d A s (Parisi.cylinder B t) hcyl hext)

end Parisi.GibbsSpecification.Proofs

public theorem Parisi.GSCylinderAdapter : Parisi.GSCylinderAdapterStatement :=
  Parisi.GibbsSpecification.Proofs.GSCylinderAdapter
