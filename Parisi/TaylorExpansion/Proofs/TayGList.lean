module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma mass_cons_eq {X : Type} (c : ℝ) (x : X) (l : List (ℝ × X)) :
    mass ((c, x) :: l) = |c| + mass l := by
  simp only [mass, List.map_cons, List.sum_cons]

private lemma tayPoly_cons (c : ℝ) (w : TayWord) (W : TayWords) (x s : Torus d L)
    (σ : Config d L) :
    tayPoly ((c, w) :: W) x s σ = c * tayWord w x s σ + tayPoly W x s σ := by
  simp only [tayPoly, evalList, List.map_cons, List.sum_cons]

private theorem tayGList_aux (N : Node d L) (m n R : ℕ) (b s : Torus d L)
    (hE : tayGEach N m n R b s) : ∀ W : TayWords,
    (∀ a ∈ W, 0 < a.2.length ∧ a.2.length < 2*m ∧ tayGSlots (n+4*m) a.2) →
    ∃ E : Expansion d L,
      mass E.children = 2 * (tayGScale m * mass W) ∧
      mass E.signals = tayGScale m * mass W ∧
      (∀ a ∈ E.children, tayGChildOK N (b+b+s) m n R a.2) ∧
      (∀ a ∈ E.signals, tayGSignalOK N (b+b+s) m n R a.2) ∧
      ∀ σ x, tayOutput E σ x =
        -(∑ y, matrix N.chain σ false x y * N.input.value σ y * tayPoly W (y+b) s σ) := by
  have hH : ∀ k : ℕ, 0 < tayGScale k := fun k => by unfold tayGScale; positivity
  intro W
  induction W with
  | nil =>
    intro _
    refine ⟨⟨[], [], ⟨0, []⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mass]
    · simp [mass]
    · intro a ha
      simp at ha
    · intro a ha
      simp at ha
    · intro σ x
      simp [tayOutput, tayPoly, evalList]
  | cons a W ih =>
    intro hW
    obtain ⟨α, w⟩ := a
    obtain ⟨hw0, hw1, hws⟩ := hW (α, w) (by simp)
    have hW' : ∀ a' ∈ W, 0 < a'.2.length ∧ a'.2.length < 2*m ∧ tayGSlots (n+4*m) a'.2 :=
      fun a' ha' => hW a' (by simp [ha'])
    obtain ⟨D, Em, hD, hEm, hI⟩ := hE w hw0 hw1 hws
    obtain ⟨Ex, hmc, hms, hcc, hsc, hid⟩ := ih hW'
    have hHpos : 0 < tayGScale m := hH m
    have habs1 : |2 * tayGScale m * α| = 2 * tayGScale m * |α| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos hHpos]
    have habs2 : |tayGScale m * α| = tayGScale m * |α| := by
      rw [abs_mul, abs_of_pos hHpos]
    refine ⟨⟨(2 * tayGScale m * α, D) :: Ex.children,
      (tayGScale m * α, Em) :: Ex.signals, Ex.correction⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show mass ((2 * tayGScale m * α, D) :: Ex.children) =
        2 * (tayGScale m * mass ((α, w) :: W))
      rw [mass_cons_eq, mass_cons_eq, habs1, hmc]
      ring
    · show mass ((tayGScale m * α, Em) :: Ex.signals) =
        tayGScale m * mass ((α, w) :: W)
      rw [mass_cons_eq, mass_cons_eq, habs2, hms]
      ring
    · intro a' ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact hD
      · exact hcc a' ha'
    · intro a' ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact hEm
      · exact hsc a' ha'
    · intro σ x
      have hI' : 2 * tayGScale m * applyChain D.chain D.input.value σ x +
          tayGScale m * applyChain Em.chain Em.shift.field σ x =
          -(∑ y, matrix N.chain σ false x y * N.input.value σ y * tayWord w (y+b) s σ) :=
        hI σ x
      have hid' : tayOutput Ex σ x =
          -(∑ y, matrix N.chain σ false x y * N.input.value σ y * tayPoly W (y+b) s σ) :=
        hid σ x
      have hs : ∑ y, matrix N.chain σ false x y * N.input.value σ y *
          (α * tayWord w (y+b) s σ + tayPoly W (y+b) s σ) =
          α * ∑ y, matrix N.chain σ false x y * N.input.value σ y * tayWord w (y+b) s σ +
          ∑ y, matrix N.chain σ false x y * N.input.value σ y * tayPoly W (y+b) s σ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      simp only [tayPoly_cons]
      simp only [tayOutput, evalList, List.map_cons, List.sum_cons] at hid' ⊢
      linear_combination α * hI' + hid' + hs

public theorem TayGList : Parisi.TayGListStatement := by
  unfold Parisi.TayGListStatement
  intro d L N m n R b s hE W hW
  exact tayGList_aux N m n R b s hE W hW

end Parisi.TaylorExpansion.Proofs
