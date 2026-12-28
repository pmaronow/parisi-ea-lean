module
public import Parisi.PinCoefficients.Statements.Grid
public import Parisi.Core.Interface
public import Parisi.Spatial.Interface
import Mathlib.Tactic.Positivity

public section
open MeasureTheory Filter
open scoped Classical
namespace Parisi
open Spatial PC Contracts

theorem PCGridBound_of_steps
    (hBasic : PCBasicStatement) (hNormal : PCNormalStatement)
    (hScale : PCGridScaleStatement) (hEighth : PCGridEighthStatement)
    (hCauchy : PCGridCauchyStatement) (hProduct : PCGridProductStatement)
    (hCost : PCGridCostStatement) : PCGridBoundStatement := by
  intro p d L B hLike hRange W y hW hW4 hy
  let a := scaleAt p B y
  let μ := (iid (Features (Torus d L))).toMeasure
  have hs := hScale p d L B y hRange.1 hy
  obtain ⟨hU, hUb⟩ := hLike.2.1 8 (by positivity) hRange.2
  obtain ⟨hm, hA, hAe⟩ := hEighth d L a (hNormal _ (fun c => 8 * a c))
  obtain ⟨hmP, hiP, hbP⟩ :=
    hProduct _ μ (hCauchy _ μ) W (likelihood p B) (PC.density a)
      hW.1 (hBasic p d L B).2.2.1 hm hW4 hU hA
  have hw : 0 ≤ ∫ z, W z ^ 4 ∂μ := integral_nonneg (fun _ => by positivity)
  exact ⟨hmP, hiP, hbP.trans (hCost p d B.card _ _ _ _ hUb hAe hs hw)⟩

theorem PCGridSample_of_steps
    (hReplica : PCGridReplicaStatement) (hBoltzmann : PCGridBoltzmannStatement) :
    PCGridSampleStatement := by
  intro p d L B i F P e
  exact (hReplica d L ((auxSpin p (torusK d L) (amp d L i B)).realized e) F (P e.1)).trans
    (congrArg (fun r => P e.1 * r) (hBoltzmann p d L B i F e))

theorem PCGridAt_of_steps
    (hBasic : PCBasicStatement) (hIncident : PCIncidentStatement)
    (hTranslate : PCGridTranslateStatement) (hGeo : GeometryStatement)
    (hBound : PCGridBoundStatement) (hSample : PCGridSampleStatement) (hCauchy : PCGridCauchyStatement)
    (hInactive : PCGridInactiveStatement) (hSupport : PCGridSupportStatement)
    (hLocal : PCGridLocalStatement) (hInvariant : PCGridInvariantStatement)
    (hChange : PCGridChangeStatement) (hEnvelope : PCGridEnvelopeStatement)
    (hCompare : PCGridCompareStatement) : PCGridAtStatement := by
  intro p d L C R hC hR hSingle hRemoval B hLike hRange F W y hF hW hW4 hy
  have hg := (hGeo d).2.2 L
  have hn := hg.2.2.2.1
  have hi := hInactive p d L B hg.1.2.1 (fun x => (hn x).2)
  have ha := hSupport p d L B (fun x => (hn x).1) (hIncident d L B)
  have hl := hLocal p d L B hi F W y hW
  have hb := hBound p d L B hLike hRange W y hW hW4 hy
  have hm := hBasic p d L B
  have he : ∀ i, gridChanged p i B F W y := by
    intro i
    have hv := (hm.2.2.2.2 i F).2
    exact hChange p d L B i F W y _ hm.1 hm.2.2.1 hW.1 hv.1 (hv.2 hF)
      hb (hInvariant p d L B W y hW) (hSample p d L B i F _)
      (hTranslate d L (scaleAt p B y))
  rw [(he .auxiliary).2, (he .original).2]
  exact hCompare p d L C R hC hR hSingle hRemoval B _ _ ha hl
    (hEnvelope d L F _ _ (hCauchy _ _) hF hb)

theorem PCGrid_of_estimates
    (hSingle : SingleTransferStatement) (hLike : PinLikelihoodStatement)
    (hRemove : PinRemovalStatement) (hRange : PCGridRangeStatement)
    (hAt : PCGridAtStatement) (hPrefactor : PCGridPrefactorStatement)
    (hExponent : PCGridExponentStatement) : PCGridStatement := by
  intro p
  obtain ⟨C, hC, hSe⟩ := hSingle p
  obtain ⟨R, hR, hRe⟩ := hRemove
  filter_upwards [hSe, hRange p, hPrefactor C R hC hR, hExponent p C R hC hR]
    with d hS hRangeD hPre hExp
  intro L B hb F W y hF hW hW4 hy
  have hgrid := hAt p d L C R hC hR (hS L) (hRe p d L) B (hLike p d L B)
    (hRangeD B.card hb) F W y hF hW hW4 hy
  have hw : 0 ≤ fourth W :=
    Real.rpow_nonneg (integral_nonneg (fun z => by positivity)) _
  have hc : 0 ≤ gridCost p d B.card := (Real.exp_pos _).le
  refine hgrid.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (hPre B.card hb) hc).trans (hExp B.card hb)) hw

theorem PCGrid_of_steps
    (hBasic : PCBasicStatement) (hIncident : PCIncidentStatement) (hNormal : PCNormalStatement)
    (hTranslate : PCGridTranslateStatement) (hSingle : SingleTransferStatement)
    (hLike : PinLikelihoodStatement) (hRemove : PinRemovalStatement) (hGeo : GeometryStatement)
    (hRange : PCGridRangeStatement) (hScale : PCGridScaleStatement)
    (hEighth : PCGridEighthStatement) (hCauchy : PCGridCauchyStatement)
    (hProduct : PCGridProductStatement) (hCost : PCGridCostStatement)
    (hInactive : PCGridInactiveStatement) (hSupport : PCGridSupportStatement)
    (hLocal : PCGridLocalStatement) (hInvariant : PCGridInvariantStatement)
    (hReplica : PCGridReplicaStatement) (hBoltzmann : PCGridBoltzmannStatement)
    (hChange : PCGridChangeStatement) (hEnvelope : PCGridEnvelopeStatement)
    (hCompare : PCGridCompareStatement) (hPrefactor : PCGridPrefactorStatement)
    (hExponent : PCGridExponentStatement) : PCGridStatement := by
  have hb := PCGridBound_of_steps hBasic hNormal hScale hEighth hCauchy hProduct hCost
  have hs := PCGridSample_of_steps hReplica hBoltzmann
  have ha := PCGridAt_of_steps hBasic hIncident hTranslate hGeo hb hs hCauchy hInactive hSupport
    hLocal hInvariant hChange hEnvelope hCompare
  exact PCGrid_of_estimates hSingle hLike hRemove hRange ha hPrefactor hExponent

end Parisi
