module
public import Parisi.SingleTransfer.Statements.Smoothing

public section
open MeasureTheory Set
open scoped ContDiff
namespace Parisi
open Parisi.ST Parisi.ST.Sm Local Contracts

theorem StSmLaplace_of_leaves
    (hDual : StSmDualStatement) (hInsert : StSmInsertStatement)
    (hKernel : StSmKernelStatement) (hDom : StSmDomStatement)
    (hUnder : StSmUnderStatement) (hBootstrap : StSmBootstrapStatement) :
    StSmLaplaceStatement := by
  intro hG I inst g hg
  have hd := hDual I
  have hf : ∀ k : (I → ℝ) → ℝ, Growth k → LaplaceFacts k :=
    fun k hk => hUnder hd k (hKernel hd k hk) (hDom hG hd k hk)
  exact ⟨hf g hg, hBootstrap I (hInsert hd) hf g hg⟩

theorem StSmScore_of_leaves
    (hLaplace : StSmLaplaceStatement) (hExponents : StSmExponentsStatement)
    (hChar : StSmCharStatement) (hShift : StSmShiftLawStatement)
    (hTranslate : StSmTranslateStatement) (hTilt : StSmTiltStatement)
    (hTransport : StSmTransportStatement) (hSlice : StSmSliceStatement)
    (hSupport : StSmSupportStatement) :
    StSmScoreStatement := by
  intro hG d L Z θ f hs hm hb hu
  obtain ⟨hsb, hsec⟩ := hSlice Z θ f hm hb
  obtain ⟨hus, hrot⟩ := hSupport Z θ f hs hm hb hu
  have law : ∀ a : W d L, ShiftLaw a :=
    fun a => hShift a (hChar hG a (hExponents a))
  have hl (w : W d L) (σ : X d L) := hLaplace hG _ (hsec w σ).1
  let T := fun σ w => Sm.tilted (ratio θ) (slice Z θ f w σ)
  have eqn (σ : X d L) (w h : W d L) : stSmooth Z θ f (w + h) σ = T σ w h := by
    refine Eq.trans ?_ (hTranslate (ratio θ) _ (hsec w σ).1 law (hl w σ).1.1 h).2
    exact integral_congr_ae (Filter.Eventually.of_forall (hrot w σ h))
  have ht (σ : X d L) (w : W d L) := hTilt (ratio θ) _ (hl w σ).1 (hl w σ).2
  have tr (σ : X d L) := hTransport (fun u => stSmooth Z θ f u σ) (T σ)
    (eqn σ) (fun w => (ht σ w).1)
  refine ⟨hus, hsb, fun σ => (tr σ).1, ?_⟩
  intro w σ v
  exact ⟨((ht σ w).2 v).1, ((tr σ).2 w v).trans ((ht σ w).2 v).2⟩

theorem StSmRegular_of_leaves
    (hSlice : StSmSliceStatement) (hMoment : StSmMomentStatement)
    (hCauchy : StSmCauchyStatement) (hMax : StSmMaxStatement)
    (hMajorant : StSmMajorantStatement) (hDirection : StSmDirectionStatement)
    (hEnergy : StSmEnergyStatement) :
    StSmRegularStatement := by
  intro hG d L Z θ f hm hb hsb hscore
  obtain ⟨hmx, hbx, hx, _⟩ := hMax f hm hb
  obtain ⟨hbm, hbb, hbn, hbi⟩ := hMajorant Z θ f hmx hbx
  refine ⟨hsb, hscore.1, hbm, hbb, ?_⟩
  intro w σ
  apply hEnergy _ _ _ (hbn w)
  intro v
  obtain ⟨hg, hi⟩ := (hSlice Z θ f hm hb).2 w σ
  obtain ⟨_, hvi, hv⟩ := hMoment hG (Col d L) v
  exact hDirection Z θ f hscore hx w σ v hi (hbi w) (hCauchy _ v hg.1 hi hvi hv).2

theorem StSmoothing_of_leaves
    (hRotation : StRotationLawStatement)
    (hDual : StSmDualStatement) (hInsert : StSmInsertStatement)
    (hKernel : StSmKernelStatement) (hDom : StSmDomStatement)
    (hUnder : StSmUnderStatement) (hBootstrap : StSmBootstrapStatement)
    (hExponents : StSmExponentsStatement) (hChar : StSmCharStatement)
    (hShift : StSmShiftLawStatement) (hTranslate : StSmTranslateStatement)
    (hTilt : StSmTiltStatement) (hTransport : StSmTransportStatement)
    (hAngle : StSmAngleStatement) (hSlice : StSmSliceStatement)
    (hSupport : StSmSupportStatement) (hMoment : StSmMomentStatement)
    (hCauchy : StSmCauchyStatement) (hMax : StSmMaxStatement)
    (hMajorant : StSmMajorantStatement) (hDirection : StSmDirectionStatement)
    (hEnergy : StSmEnergyStatement) (hAverage : StSmAverageStatement)
    (hRoot : StSmRootStatement) :
    StSmoothingStatement := by
  have hl := StSmLaplace_of_leaves hDual hInsert hKernel hDom hUnder hBootstrap
  have hs := StSmScore_of_leaves hl hExponents hChar hShift hTranslate hTilt hTransport
    hSlice hSupport
  have hr := StSmRegular_of_leaves hSlice hMoment hCauchy hMax hMajorant hDirection hEnergy
  intro hG d L Z θ f hθ hm hb hu
  obtain ⟨hsin, hq, hqθ⟩ := hAngle θ hθ
  obtain ⟨hus, hsb, hscore⟩ := hs hG Z θ f hsin hm hb hu
  obtain ⟨hmx, _, _, hxi⟩ := hMax f hm hb
  obtain ⟨_, heq⟩ := hAverage Z θ f hmx hxi (hRotation hG Z θ)
  exact ⟨hus, majorant Z θ f, hr hG Z θ f hm hb hsb hscore, hRoot θ _ _ hq hqθ heq⟩

end Parisi
