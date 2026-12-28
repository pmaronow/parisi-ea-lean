module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

private lemma flag_le_indicators {d : Dim} {L : Side} (Z : Finset (Torus d L)) (b s z : Torus d L) :
    Parisi.sRMaskFlag Z b s z ≤
      (if z + b ∈ Z then (1:ℝ) else 0) + (if z + b + s ∈ Z then (1:ℝ) else 0) := by
  unfold Parisi.sRMaskFlag
  by_cases h1 : z + b ∈ Z <;> by_cases h2 : z + b + s ∈ Z <;> norm_num [h1, h2]

private lemma sum_indicator_shift {d : Dim} {L : Side} (Z : Finset (Torus d L)) (c : Torus d L) :
    ∑ z, (if z + c ∈ Z then (1:ℝ) else 0) = (Z.card : ℝ) := by
  calc ∑ z, (if z + c ∈ Z then (1:ℝ) else 0)
      = ∑ w, (if w ∈ Z then (1:ℝ) else 0) :=
        Equiv.sum_comp (Equiv.addRight c) (fun w => if w ∈ Z then (1:ℝ) else 0)
    _ = (Z.card : ℝ) := by
        simp

private lemma sub_mem_of_mem_shiftPins {d : Dim} {L : Side} {Z : Finset (Torus d L)}
    {x u : Torus d L} (h : u ∈ Parisi.Spatial.shiftPins x Z) : u - x ∈ Z := by
  unfold Parisi.Spatial.shiftPins at h
  obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp h
  rw [← hwu]
  simpa using hw

public theorem SRMaskCount : Parisi.SRMaskCountStatement := by
  unfold Parisi.SRMaskCountStatement
  intro d L Z b s
  refine ⟨?_, ?_⟩
  · have h1 : ∑ z, (if z + b ∈ Z then (1:ℝ) else 0) = (Z.card : ℝ) :=
      sum_indicator_shift Z b
    have h2 : ∑ z, (if z + b + s ∈ Z then (1:ℝ) else 0) = (Z.card : ℝ) := by
      have := sum_indicator_shift Z (b + s)
      simpa [add_assoc] using this
    calc (∑ z, Parisi.sRMaskFlag Z b s z)
        ≤ ∑ z, ((if z + b ∈ Z then (1:ℝ) else 0) + (if z + b + s ∈ Z then (1:ℝ) else 0)) :=
          Finset.sum_le_sum (fun z _ => flag_le_indicators Z b s z)
      _ = ∑ z, (if z + b ∈ Z then (1:ℝ) else 0) + ∑ z, (if z + b + s ∈ Z then (1:ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = (Z.card : ℝ) + (Z.card : ℝ) := by rw [h1, h2]
      _ = 2 * (Z.card : ℝ) := by ring
  · intro x y hbad
    unfold Parisi.sRMaskBad at hbad
    unfold Parisi.sRMaskFlag
    rcases hbad with h | h
    · have e : (y - x) + b = (y + b) - x := by abel
      have hm : (y - x) + b ∈ Z := by
        rw [e]
        exact sub_mem_of_mem_shiftPins h
      simp [hm]
    · have e : (y - x) + b + s = (y + b + s) - x := by abel
      have hm : (y - x) + b + s ∈ Z := by
        rw [e]
        exact sub_mem_of_mem_shiftPins h
      simp [hm]

end Parisi.SwapRemainder.Proofs
