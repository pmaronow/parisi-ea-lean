module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

open Parisi

variable {d : Dim} {L : Side}

private theorem axis_apply_eq (i b : Axis d) :
    (axis i : Torus d L) b = if b = i then 1 else 0 := rfl

private theorem axis_apply_ne {i b : Axis d} (h : b ≠ i) :
    (axis i : Torus d L) b = 0 := by
  rw [axis_apply_eq]
  simp [h]

private theorem axis_apply_self (i : Axis d) :
    (axis i : Torus d L) i = 1 := by
  rw [axis_apply_eq]
  simp

private theorem axis_apply_zero {i : Axis d} (h : i.val ≠ 0) :
    (axis i : Torus d L) ⟨0, d.property⟩ = 0 := by
  apply axis_apply_ne
  intro e
  exact h (congrArg Fin.val e.symm)

public theorem sgStarCoords : Parisi.sgStarCoordsStatement := by
  unfold Parisi.sgStarCoordsStatement
  intro d L m n p q hfresh j x hx
  obtain ⟨-, hqi, hp0, hq0, hpq⟩ := hfresh
  unfold sgStar at hx
  rw [Finset.mem_insert, Finset.mem_union] at hx
  rcases hx with rfl | hx | hx
  ·
    refine ⟨axis_apply_zero (hq0 j), axis_apply_self (q j), ?_⟩
    intro k hk
    have h1 : q k ≠ q j := fun e => (ne_of_lt hk) (hqi e)
    exact axis_apply_ne h1
  ·
    rw [Finset.mem_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    unfold sgRefs at hw
    rw [Finset.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    refine ⟨?_, ?_, ?_⟩
    · show (axis (q j) : Torus d L) ⟨0, d.property⟩
          + (axis (p i) : Torus d L) ⟨0, d.property⟩ = 0
      rw [axis_apply_zero (hq0 j), axis_apply_zero (hp0 i), add_zero]
    · show (axis (q j) : Torus d L) (q j) + (axis (p i) : Torus d L) (q j) = 1
      have h2 : q j ≠ p i := (hpq i j).symm
      rw [axis_apply_self, axis_apply_ne h2, add_zero]
    · intro k hk
      show (axis (q j) : Torus d L) (q k) + (axis (p i) : Torus d L) (q k) = 0
      have h1 : q k ≠ q j := fun e => (ne_of_lt hk) (hqi e)
      have h2 : q k ≠ p i := (hpq i k).symm
      rw [axis_apply_ne h1, axis_apply_ne h2, add_zero]
  ·
    rw [Finset.mem_image] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rw [Finset.mem_filter] at hl
    obtain ⟨-, hjl⟩ := hl
    have hlj : l ≠ j := hjl.ne'
    have hqjl : q j ≠ q l := fun e => hlj (hqi e).symm
    refine ⟨?_, ?_, ?_⟩
    · show (axis (q j) : Torus d L) ⟨0, d.property⟩
          + (axis (q l) : Torus d L) ⟨0, d.property⟩ = 0
      rw [axis_apply_zero (hq0 j), axis_apply_zero (hq0 l), add_zero]
    · show (axis (q j) : Torus d L) (q j) + (axis (q l) : Torus d L) (q j) = 1
      rw [axis_apply_self, axis_apply_ne hqjl, add_zero]
    · intro k hk
      show (axis (q j) : Torus d L) (q k) + (axis (q l) : Torus d L) (q k) = 0
      have h1 : q k ≠ q j := fun e => (ne_of_lt hk) (hqi e)
      have h2 : q k ≠ q l := fun e => (ne_of_lt (lt_trans hk hjl)) (hqi e)
      rw [axis_apply_ne h1, axis_apply_ne h2, add_zero]

end Parisi.StarGeometry.Proofs
