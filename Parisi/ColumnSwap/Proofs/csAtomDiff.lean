module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem atSites_swapTest (n : ℕ) (Z : Finset (Torus d L)) (F : Test d L)
    (p q : Torus d L) (hF : AtSites n Z F) :
    AtSites n (Z.image (Equiv.swap p q)) (swapTest p q F) := by
  intro σ τ hag
  apply hF
  intro i hi y hy
  exact hag i hi (Equiv.swap p q y) (Finset.mem_image_of_mem _ hy)

private theorem unitTest_swapTest (p q : Torus d L) (F : Test d L) (hF : UnitTest F) :
    UnitTest (swapTest p q F) :=
  fun _ => hF _

private theorem radius_swap_le (R m : ℕ) (h b s : Torus d L)
    (hR : Parisi.ColumnSwap.offsetOK b s h R) (Z : Finset (Torus d L))
    (hZ : ∀ z ∈ Z, radius z ≤ 2 * R) :
    ∀ x ∈ Z.image (Equiv.swap (h + b) (h + b + s)),
      radius x ≤ 8 * R + 4 * m := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  unfold Parisi.ColumnSwap.offsetOK at hR
  obtain ⟨_, h1, h2⟩ := hR
  by_cases hp : z = h + b
  · subst hp
    rw [Equiv.swap_apply_left]
    omega
  · by_cases hq : z = h + b + s
    · subst hq
      rw [Equiv.swap_apply_right]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hp hq]
      have := hZ z hz
      omega

public theorem csAtomDiff : Parisi.csAtomDiffStatement := by
  unfold Parisi.csAtomDiffStatement
  intro hT d L b s h n R m k a hOff hU hAt hCard hRad
  have hTm : ∀ (b s h z : Torus d L) (σ : Config d L),
      move (turn b s (z + h) σ) z = turn b s h (move σ z) :=
    fun b s h z σ => hT b s h z σ
  have hmove : ∀ (σ : Config d L) (x : Torus d L),
      swapTest (h + b) (h + b + s) a.test (move σ x) =
        a.test (move (turn b s (x + h) σ) x) := by
    intro σ x
    rw [hTm b s h x σ]
    rfl
  unfold Parisi.ColumnSwap.Rep Parisi.ColumnSwap.localRad Parisi.ColumnSwap.atomDiff
  refine ⟨{ width := k, atoms :=
      [⟨a.scalar, a.offsets, a.test⟩,
       ⟨-a.scalar, a.offsets.image (Equiv.swap (h + b) (h + b + s)),
        swapTest (h + b) (h + b + s) a.test⟩] }, ?_, le_refl k, ?_, ?_⟩
  · unfold Parisi.Spatial.Form.Valid
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨hU, hAt, hCard, fun y hy => ?_⟩
      have := hRad y hy
      omega
    · refine ⟨unitTest_swapTest (h + b) (h + b + s) a.test hU,
        atSites_swapTest n a.offsets a.test (h + b) (h + b + s) hAt,
        le_trans Finset.card_image_le hCard,
        radius_swap_le R m h b s hOff a.offsets hRad⟩
  · unfold Parisi.Spatial.Form.mass
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_neg, add_zero]
    linarith
  · funext σ x
    simp only [Parisi.Spatial.Form.value, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [hmove σ x]
    ring

end Parisi.ColumnSwap.Proofs
