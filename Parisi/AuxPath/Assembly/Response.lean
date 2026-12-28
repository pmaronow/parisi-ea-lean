module
public import Parisi.AuxPath.Statements.Response

public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial AuxPath

private theorem auxPathRespRealized_of_leaves
    (weight : auxPathRespWeightStatement)
    (split : auxPathRespSplitStatement)
    (collapse : auxPathRespCollapseStatement)
    (p : Parameters) (d : Dim) (L : Side) (x y : Torus d L)
    (ha : auxFacts p d L) (ω : Noise (Torus d L)) :
    ∀ᵐ τ ∂treeLaw d L, ∃ c : ℝ, 0 < c ∧ ∀ t,
      pairLog (profileEnergy p (torusK d L) ω) x y t τ =
        Real.log (c * pairDen (pairMean x y (pairKernel p d L (ω,τ))) t) := by
  apply (ha.2.2.2.2.1 (fun _ => 1)).mono
  intro τ hτ
  let H := profileEnergy p (torusK d L) ω
  let E := fun σ => H σ + Real.log (extra (fun _ => 1) τ σ)
  obtain ⟨c, hc, he⟩ := split _ E x y (pairKernel p d L (ω,τ)) (weight _ E)
  exact ⟨c, hc, fun t => (collapse d L τ hτ H x y t).trans (congrArg Real.log (he t))⟩

private theorem auxPathRespFixed_of_leaves
    (weight : auxPathRespWeightStatement)
    (split : auxPathRespSplitStatement)
    (collapse : auxPathRespCollapseStatement)
    (ratio : auxPathRespRatioStatement)
    (diff : auxPathRespDerivStatement)
    (dom : auxPathRespDomStatement)
    (ipLog : auxPathIPLogStatement)
    (p : Parameters) (d : Dim) (L : Side) (x y : Torus d L)
    (ha : auxFacts p d L)
    (hm : Measurable (fun e => pairMean x y (pairKernel p d L e)))
    (hb : ∀ e, |pairMean x y (pairKernel p d L e)| ≤ 1)
    (ω : Noise (Torus d L)) :
    deriv (deriv (pairRoot (profileEnergy p (torusK d L) ω) x y)) 0 =
      1 - ∫ τ, pairMean x y (pairKernel p d L (ω,τ)) ^ 2 ∂treeLaw d L := by
  let _ : IsProbabilityMeasure (treeLaw d L) := by
    unfold treeLaw Cascade.markedLaw
    infer_instance
  let H := profileEnergy p (torusK d L) ω
  have hIP (t : ℝ) := ipLog d L (fun σ => H σ + t * (sign (σ x) * sign (σ y))) 1
  have heq : pairRoot H x y = fun t => ∫ τ, pairLog H x y t τ ∂treeLaw d L :=
    funext fun t => (hIP t).2.symm
  change deriv (deriv (pairRoot H x y)) 0 = _
  rw [heq]
  exact dom ratio diff _ (treeLaw d L) (fun τ => pairMean x y (pairKernel p d L (ω,τ)))
    (pairLog H x y) (hm.comp (measurable_const.prodMk measurable_id))
    (fun τ => hb (ω,τ)) (fun t => (hIP t).1)
    (auxPathRespRealized_of_leaves weight split collapse p d L x y ha ω)

theorem auxPathResponse_of_leaves
    (weight : auxPathRespWeightStatement)
    (mean : auxPathRespMeanStatement)
    (split : auxPathRespSplitStatement)
    (collapse : auxPathRespCollapseStatement)
    (ratio : auxPathRespRatioStatement)
    (diff : auxPathRespDerivStatement)
    (dom : auxPathRespDomStatement)
    (replica : auxPathRespReplicaStatement)
    (fubini : auxPathRespFubiniStatement) : auxPathResponseStatement := by
  intro kernel replicasInput ipLog p d L x y
  have ha := kernel p d L
  have hk : Measurable (pairKernel p d L) :=
    (ha.2.2.2.2.2.1 (torusK d L) (fun _ => 1) ∅).1
  let M := fun e => pairMean x y (pairKernel p d L e)
  obtain ⟨hm,hb⟩ := mean _ x y
  have hm' : Measurable M := hm.comp hk
  have hb' (e) : |M e| ≤ 1 := (hb _).2
  let J := fun ω => deriv (deriv (pairRoot (profileEnergy p (torusK d L) ω) x y)) 0
  exact fubini p d L x y M J hm' hb'
    (fun e => (replica replicasInput _ x y (pairKernel p d L e) (hb _).1).2)
    (auxPathRespFixed_of_leaves weight split collapse ratio diff dom ipLog p d L x y ha hm' hb')

end Parisi
