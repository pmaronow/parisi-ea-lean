module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem ppForm_move_move (σ : Config d L) (a x : Torus d L) :
    move (move σ a) x = move σ (a + x) := by
  funext i z
  simp only [move, add_assoc]

private theorem ppForm_cov (G : Form d L) :
    ∀ σ a x, G.value (move σ a) x = G.value σ (a + x) := by
  intro σ a x
  simp only [Form.value, ppForm_move_move]

private theorem ppForm_first (G : Form d L) (n R : ℕ) (hV : G.Valid n R) (x : Torus d L) :
    First n (fun σ => G.value σ x) := by
  intro σ τ hστ
  have hmap : G.atoms.map (fun a => a.scalar * a.test (move σ x)) =
      G.atoms.map (fun a => a.scalar * a.test (move τ x)) := by
    apply List.map_congr_left
    intro a ha
    exact congrArg (fun t => a.scalar * t)
      ((hV a ha).2.1 (move σ x) (move τ x) (fun i hi y _ => by
        simp only [move]
        rw [hστ i hi]))
  exact congrArg List.sum hmap

private theorem ppForm_abs_sum_le (σ : Config d L) (x : Torus d L) :
    ∀ l : List (Atom d L), (∀ a ∈ l, UnitTest a.test) →
      |(l.map (fun a => a.scalar * a.test (move σ x))).sum| ≤
        (l.map (fun a => |a.scalar|)).sum
  | [], _ => by simp
  | b :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have hb : |b.scalar * b.test (move σ x)| ≤ |b.scalar| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (h b (by simp) (move σ x))
    have hl := ppForm_abs_sum_le σ x l (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact le_trans (abs_add_le _ _) (add_le_add hb hl)

private theorem ppForm_abs_le_one (G : Form d L) (hU : ∀ a ∈ G.atoms, UnitTest a.test)
    (hM : G.mass ≤ 1) (σ : Config d L) (x : Torus d L) :
    |G.value σ x| ≤ 1 := by
  have h' : |G.value σ x| ≤ (G.atoms.map (fun a => |a.scalar|)).sum :=
    ppForm_abs_sum_le σ x G.atoms hU
  have hM' : (G.atoms.map (fun a => |a.scalar|)).sum ≤ 1 := hM
  exact le_trans h' hM'

private theorem ppForm_sq_le_one (G : Form d L) (hU : ∀ a ∈ G.atoms, UnitTest a.test)
    (hM : G.mass ≤ 1) (σ : Config d L) (x : Torus d L) :
    (G.value σ x) ^ 2 ≤ 1 := by
  have h : |G.value σ x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (ppForm_abs_le_one G hU hM σ x)
  rwa [sq_abs] at h

private theorem ppForm_energy (G : Form d L) (hU : ∀ a ∈ G.atoms, UnitTest a.test)
    (hM : G.mass ≤ 1) : Parisi.ppEnergy G.value 1 := by
  unfold Parisi.ppEnergy
  intro σ
  calc sizeSq (G.value σ)
      = ∑ x, (G.value σ x) ^ 2 := rfl
    _ ≤ ∑ _x : Torus d L, (1 : ℝ) :=
        Finset.sum_le_sum (fun x _ => ppForm_sq_le_one G hU hM σ x)
    _ = (Fintype.card (Torus d L) : ℝ) := by simp
    _ = 1 * (Fintype.card (Torus d L) : ℝ) := by ring

public theorem ppForm : Parisi.ppFormStatement := by
  unfold Parisi.ppFormStatement
  intro d L G n R hG
  obtain ⟨hV, hM⟩ := hG
  have hU : ∀ a ∈ G.atoms, UnitTest a.test := fun a ha => (hV a ha).1
  unfold Parisi.ppCov
  exact ⟨⟨ppForm_first G n R hV, ppForm_cov G⟩, ppForm_energy G hU hM⟩

end Parisi.PinnedPairing.Proofs
