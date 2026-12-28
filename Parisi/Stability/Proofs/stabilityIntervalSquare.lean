module
public import Parisi.Stability.Statements.Segment
public import Mathlib.Tactic.Ring

namespace Parisi.Stability.Proofs

open MeasureTheory Set

public theorem stabilityIntervalSquare : Parisi.stabilityIntervalSquareStatement := by
  intro a b hab g hg
  rcases eq_or_lt_of_le hab with h | h
  · subst h
    simp
  · have hLpos : 0 < b - a := sub_pos.mpr h
    have hvol : (volume.restrict (Ioc a b)).real (Ioc a b) = b - a := by
      rw [measureReal_restrict_apply_self, Real.volume_real_Ioc_of_le hab]
    have h1 : Integrable (fun x => g x) (volume.restrict (Ioc a b)) :=
      hg.integrableOn_Ioc
    have h2 : Integrable (fun x => g x ^ 2) (volume.restrict (Ioc a b)) :=
      (hg.pow 2).integrableOn_Ioc
    set L : ℝ := b - a with hL
    set s : ℝ := ∫ x in Ioc a b, g x with hs
    set q : ℝ := ∫ x in Ioc a b, g x ^ 2 with hq
    have hA : Integrable (fun x => L ^ 2 * g x ^ 2) (volume.restrict (Ioc a b)) :=
      h2.const_mul _
    have hB : Integrable (fun x => (2 * L * s) * g x) (volume.restrict (Ioc a b)) :=
      h1.const_mul _
    have hAB : Integrable (fun x => L ^ 2 * g x ^ 2 - (2 * L * s) * g x)
        (volume.restrict (Ioc a b)) :=
      hA.sub hB
    have hC : Integrable (fun _ : ℝ => s ^ 2) (volume.restrict (Ioc a b)) :=
      (continuous_const : Continuous fun _ : ℝ => s ^ 2).integrableOn_Ioc
    have key : 0 ≤ ∫ x in Ioc a b, (L * g x - s) ^ 2 :=
      integral_nonneg (fun x => sq_nonneg _)
    have i1 : ∫ x in Ioc a b, (L ^ 2 * g x ^ 2 - (2 * L * s) * g x + s ^ 2)
        = (∫ x in Ioc a b, (L ^ 2 * g x ^ 2 - (2 * L * s) * g x))
          + ∫ _ in Ioc a b, s ^ 2 :=
      integral_add hAB hC
    have i2 : ∫ x in Ioc a b, (L ^ 2 * g x ^ 2 - (2 * L * s) * g x)
        = (∫ x in Ioc a b, L ^ 2 * g x ^ 2) - ∫ x in Ioc a b, (2 * L * s) * g x :=
      integral_sub hA hB
    have i3 : ∫ x in Ioc a b, L ^ 2 * g x ^ 2 = L ^ 2 * q :=
      integral_const_mul _ _
    have i4 : ∫ x in Ioc a b, (2 * L * s) * g x = (2 * L * s) * s :=
      integral_const_mul _ _
    have i5 : ∫ _ in Ioc a b, s ^ 2 = L * s ^ 2 := by
      have hvol' : volume.real (Ioc a b) = L := Real.volume_real_Ioc_of_le hab
      rw [setIntegral_const, smul_eq_mul, hvol']
    have expand : ∫ x in Ioc a b, (L * g x - s) ^ 2 = L ^ 2 * q - L * s ^ 2 := by
      have e : (fun x => (L * g x - s) ^ 2)
          = fun x => L ^ 2 * g x ^ 2 - (2 * L * s) * g x + s ^ 2 := by
        funext x; ring
      rw [e, i1, i2, i3, i4, i5]
      ring
    rw [expand] at key
    have h3 : 0 ≤ L * (L * q - s ^ 2) := by
      have e2 : L * (L * q - s ^ 2) = L ^ 2 * q - L * s ^ 2 := by ring
      rw [e2]; exact key
    have h4 : 0 ≤ L * q - s ^ 2 := (mul_nonneg_iff_of_pos_left hLpos).mp h3
    linarith

end Parisi.Stability.Proofs
