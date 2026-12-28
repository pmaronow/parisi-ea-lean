module
public import Parisi.SwapRemainder.Statements.Tail
public import Parisi.SwapRemainder.Assembly.Signed

public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

theorem sRSite_of_pairing (hf : SRFiberStatement) (ha : SRAtomsStatement)
    (hback : SRPullbackStatement) (hpair : SRPairingStatement) : SRSiteStatement := by
  intro p D C d L i hC hscore law signed m n x s hm hn hs U W hU hW
  let E := taylorTail p i m x s
  let P := expect (d := d) (L := L) p i ∅
  let Q := fun F => along p i ∅ x s F 1
  have endpt : ∀ F, First n F → Q F = P (swapTest x (x+s) F) := fun F hF =>
    ((hscore i ∅ x s hs).1 n F hn hF).2.2.2 (Finset.notMem_empty _) (Finset.notMem_empty _)
  obtain ⟨hu,hv,hgap,hw,he⟩ := hback d L n x s P Q endpt U W hU hW
  obtain ⟨hp, ep⟩ := ha hf d L n P law.1
  obtain ⟨hq, eq⟩ := ha hf d L n Q (law.2 x s 1).1
  obtain ⟨rep, point, mass⟩ := signed m n x s hm hn hs
  have hD : 0 ≤ wordCost C n m := pow_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) _
  have hR : 0 ≤ (1 + (radius s:ℝ))^m := pow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) _
  have h := hpair (SRTuple d L n) (sRMass n E) (sRMass n P) (sRMass n Q) _ _
    hD (mul_nonneg hR (sRHeight p d L i m)) hp hq point mass
    (fun z => U (sRFill z)) (fun z => swapTest x (x+s) W (sRFill z))
  dsimp only [E] at h
  rw [← rep U hU, ← ep _ hu, ← eq _ hv, ← eq _ hgap, hw, he] at h
  exact h

theorem sRTail_of_site (hsite : SRSiteStatement) (havg : SRAverageStatement) :
    SRTailStatement := by
  intro p D C d L i hC hscore law signed m n b s hm hn hs U W hU hW
  have hnneg (F : Test d L) (hf : ∀ σ, 0 ≤ F σ) : 0 ≤ expect p i ∅ F :=
    integral_nonneg fun _ => integral_nonneg hf
  exact havg (Torus d L)
    (fun y => taylorTail p i m (y+b) s (fun σ => U σ y))
    (fun y => expect p i ∅ (fun σ => U σ y ^ 2))
    (fun y => expect p i ∅ (fun σ => W σ y ^ 2))
    (fun y => expect p i ∅ (fun σ => |oneSwap b s y (fun τ => U τ y) σ - W σ y|))
    (wordCost C n m) ((1 + (radius s:ℝ))^m) (hMoment p d L i m)
    (pow_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) _)
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))) (sRHeight p d L i m)
    (fun _ => hnneg _ fun _ => sq_nonneg _) (fun _ => hnneg _ fun _ => sq_nonneg _)
    (fun _ => hnneg _ fun _ => abs_nonneg _)
    (fun y => hsite p D C d L i hC hscore law signed m n (y+b) s hm hn hs _ _ (hU y) (hW y))

theorem sRTailRaise : SRTailRaiseStatement := by
  intro p C d L i h m n b s hm hn hs U W hU hW
  have h₀ := h m n b s hm hn hs U W hU hW
  have h₁ : 1 ≤ (6:ℝ)^(4*m) := one_le_pow₀ (by norm_num)
  have he : wordCost (6*C) n m = (6:ℝ)^(4*m) * wordCost C n m := by
    unfold wordCost
    rw [mul_assoc, mul_pow]
  rw [he, mul_assoc ((6:ℝ)^(4*m)), mul_assoc ((6:ℝ)^(4*m))]
  exact h₀.trans (le_mul_of_one_le_left (le_trans (abs_nonneg _) h₀) h₁)

end Parisi
