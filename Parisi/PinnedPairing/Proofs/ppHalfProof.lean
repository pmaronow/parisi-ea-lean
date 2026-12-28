module
public import Parisi.PinnedPairing.Statements.Nodes

namespace Parisi.PinnedPairing.Proofs

open Parisi Parisi.Spatial

private lemma radius_zero_eq (d : Dim) (L : Side) : radius (0 : Torus d L) = 0 := by
  simp [radius, torusDist]

private lemma move_zero_u (d : Dim) (L : Side) (σ : ℕ → Spin (Torus d L)) (x : Torus d L) :
    Parisi.u (move σ x) 0 1 0 = Parisi.u σ 0 1 x := by
  simp [Parisi.u, move]

private lemma move_unit_u (d : Dim) (L : Side) (σ : ℕ → Spin (Torus d L)) (x : Torus d L) :
    Parisi.u (move σ x) 0 1 (unit d L) = Parisi.u σ 0 1 (x + unit d L) := rfl

private lemma u_flipped (d : Dim) (L : Side) (σ : ℕ → Spin (Torus d L)) (a y : Torus d L) :
    Parisi.u (flipped σ a) 0 1 y = Parisi.u σ 0 1 (a - y) := rfl

private lemma u_abs_le {V : Type} (σ : ℕ → Spin V) (i j : ℕ) (x : V) :
    |Parisi.u σ i j x| ≤ 1 := by
  unfold Parisi.u
  generalize σ i x = a
  generalize σ j x = b
  cases a <;> cases b <;> norm_num [sign]

noncomputable def halfForm (d : Dim) (L : Side) : Form d L :=
  ⟨1, [⟨1 / 2, ({0} : Finset (Torus d L)), fun σ => Parisi.u σ 0 1 0⟩,
    ⟨-(1 / 2), ({unit d L} : Finset (Torus d L)), fun σ => Parisi.u σ 0 1 (unit d L)⟩]⟩

private lemma halfForm_value (d : Dim) (L : Side) (σ : ℕ → Spin (Torus d L)) (x : Torus d L) :
    (halfForm d L).value σ x =
      (Parisi.u σ 0 1 x - Parisi.u σ 0 1 (x + unit d L)) / 2 := by
  simp only [Form.value, halfForm, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, move_zero_u, move_unit_u]
  ring

private lemma halfForm_small (d : Dim) (L : Side) (hr : radius (unit d L) ≤ 3) :
    (halfForm d L).Small 2 3 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp [halfForm] at ha
    rcases ha with rfl | rfl
    · refine ⟨fun σ => u_abs_le σ 0 1 0, ?_, by simp [halfForm], ?_⟩
      · intro σ τ h
        have h0 := h 0 (by norm_num) 0 (by simp)
        have h1 := h 1 (by norm_num) 0 (by simp)
        simp [Parisi.u, h0, h1]
      · intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        rw [radius_zero_eq]
        norm_num
    · refine ⟨fun σ => u_abs_le σ 0 1 (unit d L), ?_, by simp [halfForm], ?_⟩
      · intro σ τ h
        have h0 := h 0 (by norm_num) (unit d L) (by simp)
        have h1 := h 1 (by norm_num) (unit d L) (by simp)
        simp [Parisi.u, h0, h1]
      · intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        exact hr
  · unfold Form.mass
    norm_num [halfForm, abs_div]

private lemma axis_ok (d : Dim) (L : Side) (hs : unit d L ≠ 0)
    (hr : radius (unit d L) = 1) : (ppAxis d L).OK (unit d L) 2 3 := by
  unfold ppAxis Shift.OK
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [radius_zero_eq]
  · simp [hr]
  · norm_num
  · norm_num
  · norm_num

public theorem ppHalfProof : Parisi.ppHalfStatement := by
  unfold Parisi.ppHalfStatement
  intro d L hg
  unfold Parisi.ppGeometry at hg
  obtain ⟨⟨hs, hr⟩, -⟩ := hg
  have hr3 : radius (unit d L) ≤ 3 := by rw [hr]; norm_num
  refine ⟨axis_ok d L hs hr, halfForm d L, halfForm_small d L hr3, rfl, ?_, ?_⟩
  · funext σ x
    rw [halfForm_value]
    rfl
  · unfold Parisi.Spatial.IsOdd
    intro σ x
    have e1 : x + x + unit d L - x = x + unit d L := by abel
    have e2 : x + x + unit d L - (x + unit d L) = x := by abel
    rw [halfForm_value, halfForm_value, u_flipped, u_flipped, e1, e2]
    ring

end Parisi.PinnedPairing.Proofs
