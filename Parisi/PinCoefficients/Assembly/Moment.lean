module
public import Parisi.PinCoefficients.Statements.Moment
public import Parisi.Spatial.Interface

public section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial Contracts PC.Mom

theorem PCMomMass_of_steps
    (hBasic : PCBasicStatement)
    (hBoltzmann : PCMomBoltzmannStatement) (hCondition : PCMomConditionStatement)
    (hErase : PCMomEraseStatement) (hNormalize : PCMomNormalizeStatement) :
    PCMomMassStatement := by
  intro p d L B i
  have hcancel := fun e => hNormalize _ B (removedEnergy p i B e)
    (removedEnergy p i B (erase B e)) (hErase p d L B i e)
  have hm : ∀ e σ, atom σ (law p i B e) = weight B (removedEnergy p i B (erase B e)) σ := by
    intro e σ
    let H := removedEnergy p i B e
    obtain ⟨hZ, hG⟩ := hBoltzmann _ H
    exact ((hCondition _ H B (boltzmann H) hZ hG).2 σ).trans (hcancel e σ).1
  refine ⟨?_, hm⟩
  intro σ
  let F := fun ρ => if ρ = σ then (1 : ℝ) else 0
  have heq : (fun e => atom σ (law p i B e)) = (fun e => numerator p i B F e ∅) := by
    funext e
    exact (hm e σ).trans (hcancel e σ).2
  rw [heq]
  exact ((hBasic p d L B).2.2.2.2 i F).1 ∅

theorem PCMomRepresentation_of_steps
    (hMass : PCMomMassStatement) (hFlip : PCMomFlipStatement)
    (hReindex : PCMomReindexStatement) (hEnergy : PCMomEnergyStatement) :
    PCMomRepresentationStatement := by
  intro p d L B A hA i F e
  obtain ⟨hinv, hset⟩ := hFlip _ B A hA
  have hm := (hMass p d L B i).2 e
  simp only [hm]
  exact hReindex _ B A (flip A) (removedEnergy p i B (erase B e))
    (fun σ => linForm (deltaVec p A σ) e.1) F hinv hset (hEnergy p d L B A hA i e)

theorem PCMomTilt_of_steps
    (hIncident : PCIncidentStatement) (hNormal : PCNormalStatement)
    (hSupport : PCMomSupportStatement) (hSize : PCMomSizeStatement)
    (hGaussian : PCMomGaussianStatement) (hExponential : PCMomExponentialStatement) :
    PCMomTiltStatement := by
  intro p d L B A hA n σ
  have hs := hSupport p d L B A hA σ
  have hv := hGaussian _ (incident B) (deltaVec p A σ) p.t d B.card p.ht
    (hIncident d L B) hs (hSize p d L A σ)
  obtain ⟨hi, he⟩ := hNormal _ (fun c => (n : ℝ) * deltaVec p A σ c)
  exact hExponential d L B (deltaVec p A σ) n p.t hs hv hi he

theorem PCMomTransfer_of_steps
    (hBasic : PCBasicStatement) (hLike : PinLikelihoodStatement)
    (hCut : PCMomCutStatement) (hLimit : PCMomLimitStatement) :
    PCMomTransferStatement := by
  intro p d L B i F g μ hF hb hg W hW hn hi
  have hprob : IsProbabilityMeasure (ambient d L) := (hBasic p d L B).2.1
  let U := fun e : Env d L => likelihood p B e.1
  have hfactor := (hLike p d L B).2.2 i
  have hU : Integrable U (ambient d L) := by
    apply integrable_of_integral_eq_one
    have hc := hfactor (fun _ => 1) (fun _ => 1) measurable_const (fun _ => by simp)
      ⟨measurable_const, fun _ _ _ => rfl⟩ (fun _ => by simp)
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using hc
  have hB : ∀ G, |F G| ≤ 1 := fun G => (abs_of_nonneg (hb G).1).trans_le (hb G).2
  have hgb : ∀ e, |g e| ≤ 1 := fun _ => hB _
  have hgi : Integrable g (ambient d L) := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun e => (Real.norm_eq_abs (g e)).trans_le (hgb e))
  have hc := hCut d L B U g hU hgi hg hgb (fun w => hfactor F w hF hB) W hW hn
  refine hLimit _ _ (ambient d L) μ Prod.fst W (fun e => U e * W e.1 * g e)
    (∫ e, g e ∂ambient d L) measurable_fst hW.1 hi ?_ hc
  intro e
  exact mul_nonneg (mul_nonneg ((hBasic p d L B).2.2.2.1 e.1).le (hn e.1)) (hb _).1

theorem PCMoment_of_estimates
    (hBasic : PCBasicStatement) (hAtom : PCMomAtomStatement)
    (hMass : PCMomMassStatement) (hRepr : PCMomRepresentationStatement)
    (hTilt : PCMomTiltStatement) (hTransfer : PCMomTransferStatement)
    (hJensen : PCMomJensenStatement) (hIntegral : PCMomIntegralStatement) :
    PCMomentStatement := by
  intro p d L B
  have hb := hBasic p d L B
  have hprob : IsProbabilityMeasure (ambient d L) := hb.2.1
  constructor
  · intro W hW hn hi
    have he := hTransfer p d L B .original (fun _ => 1) measurable_const
      (fun _ => ⟨zero_le_one, le_rfl⟩) measurable_const W hW hn hi
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using he
  intro i F hF A hA n hn
  let m := fun (σ : Spin (Torus d L)) e => atom σ (law p i B e)
  let W := fun σ => tilt n (deltaVec p A σ)
  let r := fun σ (e : Env d L) => likelihood p B e.1 * W σ e.1 * m σ e
  let f := fun e : Env d L => likelihood p B e.1 * |numerator p i B F e A| ^ n
  let C := Real.exp (2 * p.t * (n : ℝ)^2 * B.card)
  obtain ⟨hat, hsum⟩ := hAtom (Spin (Torus d L))
  have hm := (hMass p d L B i).1
  refine hIntegral _ _ (ambient d L) m r f C
    (fun σ => ⟨hm σ, fun e => (hat σ).2 (law p i B e)⟩) (fun e => hsum (law p i B e))
    ?_ ?_ ?_ ?_
  · exact (hb.2.2.1.comp measurable_fst).mul (((hb.2.2.2.2 i F).1 A).norm.pow_const n)
  · intro e
    exact mul_nonneg (hb.2.2.2.1 _).le (pow_nonneg (abs_nonneg _) _)
  · intro e
    dsimp only [f]
    rw [hRepr p d L B A hA i F e]
    exact hJensen _ (fun σ => m σ e) (fun σ => F (flip A σ))
      (fun σ => linForm (deltaVec p A σ) e.1) (likelihood p B e.1) n
      (fun σ => ((hat σ).2 _).1) (hsum _) (fun σ => hF _) (hb.2.2.2.1 _).le hn
  · intro σ
    obtain ⟨hw, hi, hwc⟩ := hTilt p d L B A hA n σ
    obtain ⟨hir, her⟩ := hTransfer p d L B i (atom σ) (hat σ).1 (hat σ).2 (hm σ)
      (W σ) hw (fun _ => (Real.exp_pos _).le) hi
    have hp : 0 ≤ ∫ e, m σ e ∂ambient d L := integral_nonneg (fun e => ((hat σ).2 _).1)
    exact ⟨hir, her.trans_le (mul_le_mul_of_nonneg_right hwc hp)⟩

theorem PCMoment_of_steps
    (hBasic : PCBasicStatement) (hIncident : PCIncidentStatement)
    (hNormal : PCNormalStatement) (hLike : PinLikelihoodStatement)
    (hAtom : PCMomAtomStatement) (hBoltzmann : PCMomBoltzmannStatement)
    (hCondition : PCMomConditionStatement) (hErase : PCMomEraseStatement)
    (hNormalize : PCMomNormalizeStatement) (hFlip : PCMomFlipStatement)
    (hReindex : PCMomReindexStatement) (hEnergy : PCMomEnergyStatement)
    (hSupport : PCMomSupportStatement) (hSize : PCMomSizeStatement)
    (hGaussian : PCMomGaussianStatement) (hExponential : PCMomExponentialStatement)
    (hCut : PCMomCutStatement) (hLimit : PCMomLimitStatement)
    (hJensen : PCMomJensenStatement) (hIntegral : PCMomIntegralStatement) :
    PCMomentStatement := by
  have hm := PCMomMass_of_steps hBasic hBoltzmann hCondition hErase hNormalize
  exact PCMoment_of_estimates hBasic hAtom hm
    (PCMomRepresentation_of_steps hm hFlip hReindex hEnergy)
    (PCMomTilt_of_steps hIncident hNormal hSupport hSize hGaussian hExponential)
    (PCMomTransfer_of_steps hBasic hLike hCut hLimit) hJensen hIntegral

end Parisi
