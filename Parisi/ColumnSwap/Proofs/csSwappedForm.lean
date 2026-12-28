module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial

private def swapAtom {d : Dim} {L : Side} (b s h : Torus d L) (a : Atom d L) : Atom d L where
  scalar := a.scalar
  offsets := a.offsets.image (Equiv.swap (h+b) (h+b+s))
  test := fun σ => a.test (turn b s h σ)

private lemma swapAtom_unit {d : Dim} {L : Side} (b s h : Torus d L) (a : Atom d L)
    (hU : UnitTest a.test) : UnitTest (swapAtom b s h a).test :=
  fun σ => hU (turn b s h σ)

private lemma swapAtom_sites {d : Dim} {L : Side} (b s h : Torus d L) (n : ℕ) (a : Atom d L)
    (hA : AtSites n a.offsets a.test) :
    AtSites n (swapAtom b s h a).offsets (swapAtom b s h a).test := by
  intro σ τ hστ
  refine hA (turn b s h σ) (turn b s h τ) ?_
  intro i hi x hx
  exact hστ i hi (Equiv.swap (h+b) (h+b+s) x) (Finset.mem_image_of_mem _ hx)

private lemma swapAtom_radius {d : Dim} {L : Side} (b s h : Torus d L) (a : Atom d L)
    (B C : ℕ) (hB : ∀ x ∈ a.offsets, radius x ≤ B)
    (hp : radius (h+b) ≤ C) (hq : radius (h+b+s) ≤ C) :
    ∀ x ∈ (swapAtom b s h a).offsets, radius x ≤ max B C := by
  intro x hx
  have hx' : x ∈ a.offsets.image (Equiv.swap (h+b) (h+b+s)) := hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · exact le_trans hq (le_max_right _ _)
  · exact le_trans hp (le_max_right _ _)
  · exact le_trans (hB y hy) (le_max_left _ _)

public theorem csSwappedForm : Parisi.csSwappedFormStatement := by
  unfold Parisi.csSwappedFormStatement
  intro hT d L b s h n R m k j a U hoff hj hU hw hm
  unfold Parisi.csTurnMoveStatement at hT
  have hmv : ∀ (z : Torus d L) (σ : Parisi.Spatial.Config d L),
      move (turn b s (z+h) σ) z = turn b s h (move σ z) :=
    fun z σ => hT b s h z σ
  have hoff' := hoff
  unfold Parisi.ColumnSwap.offsetOK at hoff'
  obtain ⟨-, hp, hq⟩ := hoff'
  have hloc : Parisi.ColumnSwap.localRad m R = 8*R+4*m := rfl
  unfold Parisi.ColumnSwap.Rep
  refine ⟨{ width := U.width, atoms := U.atoms.map (swapAtom b s h) }, ?_, ?_, ?_, ?_⟩
  · rw [hloc]
    intro a' ha'
    have ha'' : a' ∈ U.atoms.map (swapAtom b s h) := ha'
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha''
    obtain ⟨hu, hs, hc, hr⟩ := hU a0 ha0
    refine ⟨swapAtom_unit b s h a0 hu, swapAtom_sites b s h n a0 hs, ?_, ?_⟩
    · exact (Finset.card_image_le).trans hc
    · intro x hx
      exact le_trans (swapAtom_radius b s h a0 (j+2*R) (5*R) hr hp hq x hx)
        (max_le (by omega) (by omega))
  · exact hw
  · have hmass : Form.mass ({ width := U.width, atoms := U.atoms.map (swapAtom b s h) }
        : Form d L) = U.mass := by
      show (List.map (fun a => |a.scalar|) (List.map (swapAtom b s h) U.atoms)).sum
        = (List.map (fun a => |a.scalar|) U.atoms).sum
      rw [List.map_map]
      rfl
    rw [hmass]
    exact hm
  · funext σ z
    show (List.map (fun a => a.scalar * a.test (move σ z))
        (List.map (swapAtom b s h) U.atoms)).sum
      = (List.map (fun a => a.scalar * a.test (move (turn b s (z+h) σ) z)) U.atoms).sum
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a0 _ => ?_)
    show a0.scalar * a0.test (turn b s h (move σ z))
      = a0.scalar * a0.test (move (turn b s (z+h) σ) z)
    rw [hmv z σ]

end Parisi.ColumnSwap.Proofs
