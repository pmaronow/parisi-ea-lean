module
public import Parisi.PinnedPairing.Statements.Expectations

public section
namespace Parisi
open Spatial MeasureTheory

theorem ppLaws_of_cylinders (c : ppCylinderStatement) (h : ppIntegralsStatement) :
    ppLawsStatement := by
  intro d L p i aux B n U hu
  obtain ⟨hm, hb, hi⟩ := c n U hu
  exact h p i B U aux hm hb hi

theorem ppOrbit_of_mean (hm : ppMeanStatement) (ht : ppTranslateStatement) :
    ppOrbitStatement := by
  intro d L p i n U aux geo good hu
  have hf : FieldFirst n (fun σ x => U (move σ x)) := by
    intro x σ τ h
    exact hu _ _ fun j hj => funext fun z => congrFun (h j hj) (x+z)
  rw [← hm p i n _ good hf]
  simp only [ht p i n U aux geo hu]
  have hN : (Fintype.card (Torus d L) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold mean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hN]

theorem ppBoundMean_of_orbit (orbit : ppOrbitStatement) (cap : ppCapStatement) :
    ppBoundMeanStatement := by
  intro d L p i n U aux geo good hu h
  rw [orbit p i n (fun σ => |U σ|) aux geo good (fun σ τ e => congrArg abs (hu σ τ e))]
  exact cap p i n U good hu h

theorem ppPairMean_of_orbit (orbit : ppOrbitStatement) (hm : ppMeanStatement) :
    ppPairMeanStatement := by
  intro d L p i n U Z a aux geo good hu hz h
  rw [orbit p i n U aux geo good hu, hm p i n Z good hz]
  simp only [h, expect, markedAverage, integral_const_mul]

theorem ppWeight_of_pos (C : ℝ) (b P m n k : ℕ) (hc : 0 < C) :
    0 ≤ pinWeight C b P m n k := by
  unfold pinWeight tailCost pinCost
  exact le_min zero_le_one (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)
    (Real.rpow_nonneg (by positivity) _))

theorem ppDecay_of_abs (ab : ppAbsStatement) (mask : ppHitsStatement)
    :
    ppDecayStatement := by
  intro d L p i B C D P m n U hc good facts hu h k
  obtain ⟨_, ht, hn, _⟩ := mask B n k
  have hf : First (n+k) (fun σ => hits n k B σ * U σ) := by
    intro σ τ e
    exact congrArg₂ (· * ·) (ht σ τ fun j hj x _ => congrFun (e j hj) x)
      (hu σ τ fun j hj => e j (by omega))
  refine (ab p i (n+k) _ good hf).trans ?_
  simp only [abs_mul, abs_of_nonneg (hn _)]
  exact (facts.2.1 U hu k).trans
    ((mul_le_mul_of_nonneg_left h (ppWeight_of_pos C B.card P m n k hc)).trans_eq (mul_comm _ _))

end Parisi
