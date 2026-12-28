module
public import Parisi.PinCoefficients.Statements.Integration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial PC

theorem PCFieldIntegral_of_translate (tr : PCGridTranslateStatement)
    (identity : PCFieldDensityStatement) : PCFieldIntegralStatement := by
  intro p d L B G hG hI β
  let a := pinVec p B β
  have he : (fun e => G (move a e)) = G := funext (hG.2 β)
  obtain ⟨hi, hv⟩ := tr d L a G hG.1
  rw [he] at hi hv
  have heq : (fun e => G e * mono β (field p B e)) =
      fun e => mgf p β * (PC.density a e.1 * G e) := by
    funext e
    rw [identity p d L B β e]
    exact mul_comm _ _ |>.trans (mul_assoc _ _ _)
  rw [heq, integral_const_mul, ← hv]
  exact ⟨(hi.mp hI).const_mul _, rfl⟩

theorem PCWordMoment_of_cauchy (basic : PCBasicStatement) (mom : PCMomentStatement)
    (cs : PCGridCauchyStatement) (sq : PCWeightSquareStatement)
    (weighted : PCWeightedCSStatement) : PCWordMomentStatement := by
  intro p d L B W hW i k hk A ha
  have hb := basic p d L B
  have hpos : 1 ≤ 2*k := by omega
  obtain ⟨hN, hm⟩ := (mom p d L B).2 i (fun _ => 1)
    (fun _ => le_of_eq (abs_of_pos zero_lt_one)) A ha (2*k) hpos
  obtain ⟨hU, hu⟩ := sq cs mom p d L B W hW
  obtain ⟨hi, h⟩ := weighted _ (ambient d L) (cs _ _) (fun e => likelihood p B e.1)
    (fun e => W e.1) (fun e => numerator p i B (fun _ => 1) e A)
    (hb.2.2.1.comp measurable_fst) (hW.1.1.comp measurable_fst)
    ((hb.2.2.2.2 i (fun _ => 1)).1 A) (fun e => (hb.2.2.2.1 e.1).le) k hU hN
  have he : Real.sqrt (Real.exp (2 * p.t * ((↑(2*k : ℕ)):ℝ)^2 * B.card)) =
      Real.exp (4 * p.t * (k:ℝ)^2 * B.card) := by
    rw [← Real.exp_half]
    push_cast
    congr 1
    ring
  exact ⟨hi, h.trans (mul_le_mul hu ((Real.sqrt_le_sqrt hm).trans_eq he)
    (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hu))⟩

theorem PCMajor_of_words (words : PCWordMomentStatement) (sumMajor : PCSumMajorStatement) :
    PCMajorStatement :=
  sumMajor words

theorem PCCap_of_regular (basic : PCBasicStatement) (inv : PCInvariantStatement)
    (reg : PCRegularStatement) (main : PCMajorStatement) (fields : PCFieldIntegralStatement)
    (word : PCFieldWordStatement) (add : PCSumFieldStatement) : PCCapStatement := by
  apply add word fields main
  intro p d L B W hW i k
  have hp := (basic p d L B).2.2.2.1
  obtain ⟨hw, hn⟩ := inv basic p d L B W hW.1
  refine ⟨(reg p d L B W hp hw hn i (fun _ => 1)).1 k, ?_⟩
  intro e
  exact mul_nonneg (mul_nonneg (hp _).le (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)

theorem PCCoeffRegular_of_major (basic : PCBasicStatement) (inv : PCInvariantStatement)
    (reg : PCRegularStatement) (main : PCMajorStatement) (expansion : PCExpansionStatement)
    (dom : PCCoeffDomStatement) : PCCoeffRegularStatement := by
  intro p d L B F W hF hW i β
  have hp := (basic p d L B).2.2.2.1
  obtain ⟨hw, hn⟩ := inv basic p d L B W hW.1
  have hr := (reg p d L B W hp hw hn i F).2 β
  exact ⟨hr, dom p d L B F W i β hp hr.1
    (main p d L B W hW i ((∑ x, β x)+1) (Nat.succ_pos _)).1
    ((expansion p d L B i F hF).1 β)⟩

theorem PCIntegrated_of_bounds (basic : PCBasicStatement) (expansion : PCExpansionStatement)
    (fields : PCFieldIntegralStatement) (cap : PCCapStatement)
    (coeffs : PCCoeffRegularStatement) (polyInt : PCLowStatement) (res : PCResidualStatement)
    (shift : PCShiftMeasStatement) (dom : PCDominateStatement) : PCIntegratedStatement := by
  intro p d L B F W hF hW
  refine ⟨fun i β => (coeffs p d L B F W hF hW i β).2, ?_⟩
  intro i q hq y hy ht
  obtain ⟨hl, hlv⟩ := polyInt coeffs fields p d L B F W hF hW i q y
  obtain ⟨hc, hcv⟩ := cap p d L B W hW i (q+1) (Nat.succ_pos _)
  let A := if B.card = 0 then (0:ℝ) else count B.card q * (tau d * ((B.card:ℝ)+1)) ^ (q+1)
  have hA : 0 ≤ A := by
    unfold A count tau
    split <;> positivity
  have hd := dom expansion p d L B F W hF (basic p d L B).2.2.2.1 i q hq y hy ht
  obtain ⟨hi, h⟩ := res _ (ambient d L) (shifted p i B F W y) (low p i B F W q y)
    _ A _ (shift basic p d L B F W hW.1.1 i y) hl hc hcv hA hd
  rw [hlv] at h
  refine ⟨hi, h.trans_eq ?_⟩
  unfold A penalty
  by_cases hb : B.card = 0
  · simp only [ite_eq_left hb, zero_mul, mul_zero]
  · rw [ite_eq_right hb, ite_eq_right hb, mul_pow]
    ring

theorem PCIntegrated_of_steps (basic : PCBasicStatement) (translate : PCGridTranslateStatement)
    (mom : PCMomentStatement) (expansion : PCExpansionStatement) (cs : PCGridCauchyStatement)
    (identity : PCFieldDensityStatement) (inv : PCInvariantStatement) (reg : PCRegularStatement)
    (sq : PCWeightSquareStatement) (weighted : PCWeightedCSStatement)
    (sumMajor : PCSumMajorStatement) (word : PCFieldWordStatement) (add : PCSumFieldStatement)
    (coeffDom : PCCoeffDomStatement) (polyInt : PCLowStatement) (dom : PCDominateStatement)
    (shift : PCShiftMeasStatement) (res : PCResidualStatement) : PCIntegratedStatement := by
  have fields := PCFieldIntegral_of_translate translate identity
  have main := PCMajor_of_words (PCWordMoment_of_cauchy basic mom cs sq weighted) sumMajor
  have cap := PCCap_of_regular basic inv reg main fields word add
  have coeffs := PCCoeffRegular_of_major basic inv reg main expansion coeffDom
  exact PCIntegrated_of_bounds basic expansion fields cap coeffs polyInt res shift dom

end Parisi
