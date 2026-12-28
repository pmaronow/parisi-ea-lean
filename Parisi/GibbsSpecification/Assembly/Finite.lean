module
public import Parisi.GibbsSpecification.Statements.Finite

public section
open MeasureTheory Filter Set
namespace Parisi
open Contracts Main

theorem gsResidual_of_update (hc : GSCylinderStatement) (he : GSLatticeEnergyStatement)
    (hu : GSUpdateStatement) : GSResidualStatement := by
  intro p d A s D hD hx z
  have h₁ : (∫ τ, gsProbe A s D τ ∂z.2.toMeasure) =
      z.2.toMeasure.real (cylinder A s ∩ D) :=
    integral_indicator_one (((hc d A s).isOpen.measurableSet).inter hD)
  have h₂ := funext (hu he p d A s D hx z.1)
  unfold SpinGlass.fullResidual gsInsert DLRResidual
  dsimp only
  rw [h₁, h₂, integral_indicator hD]

theorem gsPoint_of_side (hc : GSCylinderStatement) (hp : GSProbeStatement)
    (hr : GSResidualStatement) (hs : GSSideZeroStatement) : GSPointStatement := by
  intro p d A B s t h
  obtain ⟨hx, hf, hb⟩ := hp d A B s t h
  filter_upwards [hs p d A (A ∪ B) _ hf hb] with L hL
  intro ω
  exact abs_eq_zero.mp ((hr p d A s _ (hc d B t).isOpen.measurableSet hx _).symm.trans (hL ω))

theorem gsEventual_of_point (hk : SpinKernelStatement) (hw : WeakLawsStatement)
    (hc : GSContinuousStatement) (hp : GSPointStatement) : GSEventualStatement := by
  intro p d A B s t h
  have : BorelSpace (Law (Spin (Lattice d))) := (hw.1 (Spin (Lattice d))).1
  have hm := measurableSet_eq_fun (hc p d A B s t).measurable (measurable_const (a := (0 : ℝ)))
  filter_upwards [hp p d A B s t h] with L hL
  exact (ae_map_iff (hk.2.2.2 p d L).2.aemeasurable hm).mpr (Eventually.of_forall hL)

theorem gsFinite_of_update
    (hg : GeometryStatement) (hk : SpinKernelStatement) (hw : WeakLawsStatement)
    (ha : GSAnalyticStatement) (he : GSEnergyStatement) (hr : GSRangeStatement)
    (hp : GSProbeStatement) (hu : GSUpdateStatement) (hz : GSCutZeroStatement)
    (hs : GSSideTransferStatement) : GSFiniteStatement :=
  let r := gsResidual_of_update ha.1 he.1 hu
  let t := gsPoint_of_side ha.1 hp r (hs hg hr he.2 hz)
  ⟨r, t, gsEventual_of_point hk hw ha.2.1 t⟩

end Parisi
