module
public import Parisi.SwapRemainder.Statements.Signed

public section
noncomputable section
open Set
namespace Parisi
open Spatial

theorem sRHeight : SRHeightStatement := by
  intro p d L i m
  exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)

theorem sRRepresent_of_taylor (hf : SRFiberStatement) (ha : SRAtomsStatement)
    (ht : SRWeightedTaylorStatement) : SRRepresentStatement := by
  intro p C d L i law jet m n x s hn hs U hU
  exact ht (SRTuple d L n) m (fun z => U (sRFill z))
    (fun z => along p i ∅ x s (sRAtom z)) (along p i ∅ x s U)
    (fun θ => (ha hf d L n _ (law.2 x s θ).1).2 U hU)
    (fun z => (jet n x s hn hs _ (hf d L n z).2.1).1)

theorem sRSigned_of_bounds (hf : SRFiberStatement) (ha : SRAtomsStatement)
    (hr : SRRepresentStatement) (hp : SRPointStatement) (hsign : SRSignsStatement)
    (ht : SRTaylorBoundStatement) (hmom : SRMomentCostStatement) : SRSignedStatement := by
  intro p C d L i hC law jet high m n x s hm hn hs
  have rep := hr p C d L i law jet m n x s hn hs
  refine ⟨rep, ?_, ?_⟩
  · intro z
    refine hp C _ _ n m
      (fun j => iteratedDerivWithin j (along p i ∅ x s (sRAtom z)) (Icc 0 1) 0)
      hC ((ha hf d L n _ law.1).1 z) ((ha hf d L n _ (law.2 x s 1).1).1 z) hn hm ?_
    have h := (jet n x s hn hs _ (hf d L n z).2.1).2 m hm
    have he : (fun σ => |sRAtom z σ|) = sRAtom z :=
      funext fun σ => abs_of_nonneg ((hf d L n z).2.2.1 σ).1
    intro j hj
    have h' := h.1 j hj
    rw [he] at h'
    exact h'
  · obtain ⟨U, hU, hu, hsum⟩ := hsign d L n _ rep
    have hj := jet n x s hn hs U hU
    have hb : |taylorTail p i m x s U| ≤ wordCost C n m * rowMoment p i m s :=
      ht m _ _ hm (hj.1 (2*m)) ((hj.2 m hm).2 hu)
    rw [← hsum]
    exact (le_abs_self _).trans (hb.trans
      (hmom n m C _ _ _ hC (Nat.cast_nonneg _) (sRHeight p d L i m) (high.2 s hs m hm)))

theorem sRLinear_of_signed : SRLinearStatement := by
  intro p C d L i h m n x s hm hn hs U hU
  have rep := (h m n x s hm hn hs).1
  have hsum : First n (fun σ => ∑ z, U z σ) :=
    fun σ τ hστ => Finset.sum_congr rfl (fun z _ => hU z σ τ hστ)
  rw [rep _ hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun z _ => (rep (U z) (hU z)).symm)

end Parisi
