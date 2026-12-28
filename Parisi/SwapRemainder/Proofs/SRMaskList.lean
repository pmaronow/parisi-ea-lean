module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

open Parisi.Spatial

private lemma abs_list_sub_le {ι : Type} (l : List ι) (s t u e : ι → ℝ)
    (h : ∀ a ∈ l, |t a - u a| ≤ e a) :
    |(l.map (fun a => s a * t a)).sum - (l.map (fun a => s a * u a)).sum|
      ≤ (l.map (fun a => |s a| * e a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : |t a - u a| ≤ e a := h a (by simp)
    have hl : ∀ c ∈ l, |t c - u c| ≤ e c := fun c hc => h c (by simp [hc])
    have ih' := ih hl
    simp only [List.map_cons, List.sum_cons]
    have key : s a * t a + (l.map (fun c => s c * t c)).sum
        - (s a * u a + (l.map (fun c => s c * u c)).sum)
        = s a * (t a - u a)
          + ((l.map (fun c => s c * t c)).sum - (l.map (fun c => s c * u c)).sum) := by
      ring
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih'

private lemma sum_list_weighted_flag {d : Dim} {L : Side} (l : List (Atom d L))
    (b s : Torus d L) :
    ∑ z, (l.map (fun a => |a.scalar| * (2 * sRMaskFlag a.offsets b s z))).sum
      = (l.map (fun a => |a.scalar| * (2 * ∑ z, sRMaskFlag a.offsets b s z))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, ← Finset.mul_sum]

private lemma weighted_le {d : Dim} {L : Side} (l : List (Atom d L)) (b s : Torus d L)
    (v : ℕ) (h : ∀ a ∈ l, (∑ z, sRMaskFlag a.offsets b s z) ≤ 2 * (v:ℝ)) :
    (l.map (fun a => |a.scalar| * (2 * ∑ z, sRMaskFlag a.offsets b s z))).sum
      ≤ 4 * (v:ℝ) * (l.map (fun a => |a.scalar|)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : (∑ z, sRMaskFlag a.offsets b s z) ≤ 2 * (v:ℝ) := h a (by simp)
    have hl : ∀ c ∈ l, (∑ z, sRMaskFlag c.offsets b s z) ≤ 2 * (v:ℝ) :=
      fun c hc => h c (by simp [hc])
    have ih' := ih hl
    simp only [List.map_cons, List.sum_cons]
    have hA : |a.scalar| * (2 * ∑ z, sRMaskFlag a.offsets b s z)
        ≤ |a.scalar| * (2 * (2 * (v:ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    nlinarith [hA, ih']

private lemma flag_nonneg {d : Dim} {L : Side} (Z : Finset (Torus d L)) (b s z : Torus d L) :
    0 ≤ sRMaskFlag Z b s z := by
  unfold sRMaskFlag
  split_ifs <;> norm_num

public theorem SRMaskList : Parisi.SRMaskListStatement := by
  intro d L F v b s sw σ hmass hatoms
  unfold sRMaskVariation
  refine ⟨fun z => (F.atoms.map (fun a => |a.scalar| * (2 * sRMaskFlag a.offsets b s z))).sum,
    ?_, ?_, ?_⟩
  · intro z
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (flag_nonneg _ _ _ _))
  · dsimp only
    rw [sum_list_weighted_flag]
    refine (weighted_le F.atoms b s v (fun a ha => (hatoms a ha).1)).trans ?_
    have hm : (F.atoms.map (fun a => |a.scalar|)).sum ≤ 1 := hmass
    exact mul_le_of_le_one_right (by positivity) hm
  · intro x y
    simp only [Form.value]
    exact abs_list_sub_le F.atoms (fun a => a.scalar) (fun a => a.test (move (sRMaskMove sw b s y σ) x))
      (fun a => a.test (move σ x)) (fun a => 2 * sRMaskFlag a.offsets b s (y - x))
      (fun a ha => (hatoms a ha).2 x y)

end Parisi.SwapRemainder.Proofs
