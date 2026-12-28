module
public import Parisi.MomentBound.Statements.Transfer

@[expose] public section
namespace Parisi
open Spatial Contracts Filter

theorem mbAlong_of_zero : MbAlongStatement := by
  intro p d L i B U x s _
  have h : swappedProfile x s 0 = torusK d L := by
    funext z w
    simp [swappedProfile]
  simp only [along, h, expect]

theorem mbPinCompare_of_law : MbPinCompareStatement := by
  intro p C d L i m hu law he
  have h := (law 2 (mbU d L m) (by decide) he.1 0 (unit d L) hu.1 0
    ⟨le_rfl, zero_le_one⟩).2.1 he
  have hc : (mbB d L).card = 2 := Finset.card_pair_eq_two_iff.mpr (Ne.symm hu.1)
  have hp : pinCost C (mbB d L).card 2 0 = mbP C := by
    rw [hc]
    unfold pinCost mbP
    congr 1
    push_cast
    ring
  rw [mbAlong_of_zero p d L i ∅ _ _ _ he.1,
      mbAlong_of_zero p d L i (mbB d L) _ _ _ he.1, hp] at h
  exact ⟨(inv_mul_le_iff₀ (Real.exp_pos _)).mp h.1, h.2⟩

theorem mbEven_of_star : MbEvenStatement := by
  intro star p
  obtain ⟨_, _, hv⟩ := star p
  refine hv.mono ?_
  intro d hd L m hu hm hr
  have hc : ((mbB d L).card:ℝ) = 2 := by
    exact_mod_cast (show (mbB d L).card = 2 from
      Finset.card_pair_eq_two_iff.mpr (Ne.symm hu.1))
  have h := (hd L).1 m (mbB d L) (by omega) (by simp [mbB]) (by simp [mbB])
    (hc.le.trans hr.1)
  exact (h.2 (hc.le.trans hr.2.1) hr.2.2.1).trans hr.2.2.2

theorem mbTransfer_of_children (rows : MbRowsStatement) (law : MbLawStatement)
    (first : MbFirstStatement) (extTest : MbEligibleStatement)
    (rawTest : MbRawMomentStatement) : MbTransferStatement := by
  intro geo p C d L m facts pin diff
  have hr := rows geo d L
  have he := extTest d L m hr.2.1 (first d L).1
  have h i := mbPinCompare_of_law p C d L i m hr.1 (pin i) he
  have ho := (h .original).1
  have ha := (h .auxiliary).2
  rw [rawTest p d L .original m (law p d L facts _ _) he] at ho
  rw [rawTest p d L .auxiliary m (law p d L facts _ _) he] at ha
  change |mbRawMoment p d L .original m - mbRawMoment p d L .auxiliary m| ≤ _ at diff
  have hdiff := sub_le_iff_le_add'.mp (le_trans (le_abs_self _) diff)
  exact ho.trans (mul_le_mul_of_nonneg_left (hdiff.trans (add_le_add ha le_rfl))
    (Real.exp_pos _).le)

theorem mbExtend_of_children (hsq : MbHSqStatement) (hh : MbHBoundStatement)
    (path : MbPathStatement) : MbExtendStatement := by
  intro p I d L hi high bound m hm i
  have h := hsq p I d L i m hi hm.1 (bound m hm i)
  refine ⟨?_, hh I d m _ hi hm.1 h⟩
  intro s hs
  exact path I d m (radius s) _ _ hm.1 h ((high i).2 s hs m hm.1)

theorem mbFour_of_moments (logs : MbLogsStatement) (units : MbUnitStatement) :
    MbFourStatement := by
  intro momentsFact p
  obtain ⟨C, _, hc⟩ := momentsFact p
  refine ⟨Real.exp (C * (4:ℝ)^5) * (1 + (1:ℝ))^(2*4), by positivity, ?_⟩
  refine (hc.and (logs 0)).mono ?_
  intro d hd L i s hs
  have hn : s ≠ 0 := by
    intro h
    rw [h, (units d L).2.2.2] at hs
    contradiction
  have h := (hd.1 L 4 hd.2.2 i).1 s hn
  rw [hs] at h
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

end Parisi
