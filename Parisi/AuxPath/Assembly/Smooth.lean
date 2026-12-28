module
public import Parisi.AuxPath.Statements.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Basic

public section
noncomputable section
namespace Parisi
open Spatial Set MeasureTheory
open scoped ContDiff

private theorem auxPathSmAdvance_of_leaves
    (hExp : auxPathSmExpStatement) (hRatio : auxPathSmRatioStatement)
    (hLog : auxPathSmLogStatement) (hEnvelope : auxPathSmEnvelopeStatement)
    (hTranslate : auxPathSmTranslateStatement) (hUnder : auxPathSmUnderStatement)
    (hIterate : auxPathSmIterateStatement) (hAverage : auxPathSmAverageStatement)
    (hConvex : auxPathSmConvexStatement) (hShift : auxPathSmShiftConvexStatement)
    (hLift : auxPathSmLiftStatement) (hG : Contracts.GaussianStatement)
    (d : Dim) (L : Side) (s : ℝ) (j : ℕ) (hj : j < depth d)
    (hB : auxPathSmBounded (auxPathSmBack d L s j))
    (hC : ConvexOn ℝ univ (auxPathSmBack d L s j)) :
    (auxPathSmBounded (auxPathSmBack d L s (j+1)) ∧
      ConvexOn ℝ univ (auxPathSmBack d L s (j+1))) ∧
    ∀ (H : Spin (Torus d L) → ℝ) (x : Vec d L),
      Integrable (fun y => Real.exp (auxPathSmRate d j *
        backward H s j (fun a => x a + s * Real.sqrt (delta d) * y a)))
        (iid (Torus d L)).toMeasure := by
  obtain ⟨hm, T, hT, hrec⟩ := hLift d L s j hj
  let F := auxPathSmBack d L s j
  let m := auxPathSmRate d j
  let W := fun u => Real.exp (m * F u)
  have hW := hExp _ F m hB
  have hloc := hEnvelope hG _ _ T F m hB
  have hint := hTranslate _ _ T W hW hloc
  have hdiff := hUnder _ _ T W hW hloc hint
  have horders := hIterate _ _ T W hdiff
  have hrel := hAverage _ _ T W hW hint horders
  constructor
  · rw [hrec]
    exact ⟨hLog hRatio _ _ m hm hrel, hShift hConvex _ _ T F m hm hC hint.1⟩
  · intro H x
    have hz := hint.1 (H,x)
    simp only [hT] at hz
    exact hz

private theorem auxPathSmStart_of_leaves
    (hRatio : auxPathSmRatioStatement) (hLog : auxPathSmLogStatement)
    (hConvex : auxPathSmConvexStatement) (hTerminal : auxPathSmTerminalStatement)
    (hCount : auxPathSmCountStatement) (d : Dim) (L : Side) (s : ℝ) :
    auxPathSmBounded (auxPathSmBack d L s 0) ∧ ConvexOn ℝ univ (auxPathSmBack d L s 0) := by
  have hb := hLog hRatio _ _ 1 one_pos (hTerminal d L)
  have base : auxPathSmBack d L s 0 =
      fun w : AuxPathSmSpace d L => Real.log (auxPathSmPartition w) := by
    funext w
    simp only [auxPathSmBack, backward, auxPathSmPartition]
  rw [base]
  simpa only [div_one] using And.intro hb (hCount hConvex d L)

theorem auxPathSmooth_of_leaves
    (hExp : auxPathSmExpStatement) (hRatio : auxPathSmRatioStatement)
    (hLog : auxPathSmLogStatement) (hEnvelope : auxPathSmEnvelopeStatement)
    (hTranslate : auxPathSmTranslateStatement) (hUnder : auxPathSmUnderStatement)
    (hIterate : auxPathSmIterateStatement) (hAverage : auxPathSmAverageStatement)
    (hConvex : auxPathSmConvexStatement) (hShift : auxPathSmShiftConvexStatement)
    (hTerminal : auxPathSmTerminalStatement) (hCount : auxPathSmCountStatement)
    (hLift : auxPathSmLiftStatement) (hLinear : auxPathSmLinearStatement)
    (hSum : auxPathSmSumStatement) (hTangent : auxPathSmTangentStatement)
    (hQuadratic : auxPathSmQuadraticStatement) (hPotential : auxPathSmPotentialStatement) :
    Contracts.GaussianStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
      (∀ s ∈ Icc (0:ℝ) 1, ∀ σ : Spin (Torus d L),
        ContDiff ℝ ∞ (potential p s σ) ∧
        (∀ z v : Inputs d L → ℝ, (∑ i, v i ^ 2) ≤
          deriv (deriv (fun t : ℝ => potential p s σ (z + t • v))) 0) ∧
        Integrable (fun z => Real.exp (pathLog p s z σ)) (iid (Inputs d L)).toMeasure) ∧
      (∀ k ≤ depth d, ∀ z : Inputs d L → ℝ, ContDiff ℝ ∞ (levelFun p z 1 k)) ∧
      (∀ (s : ℝ) (j : ℕ), j ≤ depth d →
        ContDiff ℝ ∞ (fun w : (Spin (Torus d L) → ℝ) × Vec d L =>
          backward w.1 s j w.2)) ∧
      (∀ (s : ℝ) (j : ℕ), j < depth d →
        ∀ (H : Spin (Torus d L) → ℝ) (x : Vec d L),
        Integrable (fun y => Real.exp ((((levels d : ℝ) - (j+1 : ℕ)) / levels d) *
          backward H s j (fun a => x a + s * Real.sqrt (delta d) * y a)))
          (iid (Torus d L)).toMeasure) := by
  intro hG p d L
  have step := auxPathSmAdvance_of_leaves hExp hRatio hLog hEnvelope hTranslate hUnder
    hIterate hAverage hConvex hShift hLift hG d L
  have joint (s : ℝ) : auxPathSmJoint d L s := by
    intro j hj
    induction j with
    | zero => exact auxPathSmStart_of_leaves hRatio hLog hConvex hTerminal hCount d L s
    | succ j ih =>
      obtain ⟨hb,hc⟩ := ih (Nat.le_of_succ_le hj)
      exact (step s j hj hb hc).1
  refine ⟨?_, ?_, fun s j hj => (joint s j hj).1.1, ?_⟩
  · intro s _ σ
    obtain ⟨hd,hc⟩ := hSum p d L s (joint s) (hLinear p d L s) σ
    obtain ⟨hp,hv⟩ := hPotential hQuadratic _ (fun z => pathLog p s z σ) hd hc
    exact ⟨hp, hv, hTangent hG _ (fun z => pathLog p s z σ) hd hc⟩
  · intro k _ z
    let H := profileEnergy p (torusK d L) (noisePart z)
    have ha : ContDiff ℝ ∞ (fun x : Vec d L => (H,x)) :=
      contDiff_const.prodMk contDiff_id
    exact (joint 1 (depth d - k) (Nat.sub_le _ _)).1.1.comp ha
  · intro s j hj
    obtain ⟨hb,hc⟩ := joint s j hj.le
    exact (step s j hj hb hc).2

end Parisi
