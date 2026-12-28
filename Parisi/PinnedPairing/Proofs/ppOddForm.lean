module
public import Parisi.PinnedPairing.Statements.Nodes

namespace Parisi.PinnedPairing.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private noncomputable def halfAtom (a : Atom d L) : Atom d L :=
  ⟨a.scalar / 2, a.offsets, a.test⟩

private noncomputable def reflAtom (r : Torus d L) (a : Atom d L) : Atom d L :=
  ⟨-(a.scalar / 2), a.offsets.image (fun w => r - w), fun σ => a.test (flipped σ r)⟩

private noncomputable def oddForm (r : Torus d L) (G : Form d L) : Form d L :=
  ⟨G.width, G.atoms.map halfAtom ++ G.atoms.map (reflAtom r)⟩

private theorem flip_move (σ : Config d L) (r x : Torus d L) :
    flipped (move σ x) r = move (flipped σ (x + x + r)) x := by
  funext i z
  simp only [flipped, move]
  congr 1
  abel

private theorem flipped_flipped (σ : Config d L) (a : Torus d L) :
    flipped (flipped σ a) a = σ := by
  funext i z
  simp only [flipped, sub_sub_cancel]

private theorem sum_map_half_abs (f : Atom d L → Atom d L)
    (hf : ∀ b, |(f b).scalar| = |b.scalar| / 2) (l : List (Atom d L)) :
    ((l.map f).map (fun a => |a.scalar|)).sum = (l.map (fun a => |a.scalar|)).sum / 2 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, ih, hf]
    ring

private theorem sum_value_half (σ : Config d L) (x : Torus d L) (l : List (Atom d L)) :
    ((l.map halfAtom).map (fun a => a.scalar * a.test (move σ x))).sum =
      (l.map (fun a => a.scalar * a.test (move σ x))).sum / 2 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, ih, halfAtom]
    ring

private theorem sum_value_refl (r x : Torus d L) (σ : Config d L) (l : List (Atom d L)) :
    ((l.map (reflAtom r)).map (fun a => a.scalar * a.test (move σ x))).sum =
      -((l.map (fun a => a.scalar * a.test (move (flipped σ (x + x + r)) x))).sum) / 2 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, ih, reflAtom, flip_move]
    ring

private theorem mass_oddForm (r : Torus d L) (G : Form d L) :
    (oddForm r G).mass = G.mass := by
  simp only [Form.mass, oddForm, List.map_append, List.sum_append]
  rw [sum_map_half_abs halfAtom (fun b => by simp only [halfAtom, abs_div, abs_two]) G.atoms,
    sum_map_half_abs (reflAtom r) (fun b => by simp only [reflAtom, abs_neg, abs_div, abs_two])
      G.atoms]
  ring

private theorem value_oddForm (r : Torus d L) (G : Form d L) :
    (oddForm r G).value = Parisi.ppOdd r G.value := by
  funext σ x
  simp only [oddForm, Form.value, Parisi.ppOdd, List.map_append, List.sum_append]
  rw [sum_value_half, sum_value_refl]
  ring

private theorem isOdd_ppOdd (r : Torus d L) (Y : Field d L) :
    IsOdd r (Parisi.ppOdd r Y) := by
  unfold IsOdd
  intro σ x
  simp only [Parisi.ppOdd]
  rw [flipped_flipped]
  ring

private theorem small_oddForm (r : Torus d L) (n R : ℕ) (G : Form d L)
    (hg : Parisi.ppGeometry d L) (hG : G.Small n R) :
    (oddForm r G).Small n (radius r + R) := by
  unfold Parisi.ppGeometry at hg
  unfold Form.Small at hG ⊢
  obtain ⟨hV, hM⟩ := hG
  unfold Form.Valid at hV ⊢
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      obtain ⟨hu, hA, hc, hr⟩ := hV b hb
      exact ⟨hu, hA, hc, fun x hx => le_trans (hr x hx) (Nat.le_add_left R (radius r))⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      obtain ⟨hu, hA, hc, hr⟩ := hV b hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro σ
        exact hu (flipped σ r)
      · intro σ τ hστ
        exact hA (flipped σ r) (flipped τ r)
          (fun i hi w hw => hστ i hi (r - w) (Finset.mem_image_of_mem _ hw))
      · exact le_trans Finset.card_image_le hc
      · intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
        exact le_trans (hg.2.2.1 r w) (Nat.add_le_add_left (hr w hw) _)
  · rw [mass_oddForm]
    exact hM

public theorem ppOddForm : Parisi.ppOddFormStatement := by
  unfold Parisi.ppOddFormStatement
  intro d L G r n R hg hG
  exact ⟨oddForm r G, small_oddForm r n R G hg hG, le_rfl, value_oddForm r G,
    by rw [value_oddForm]; exact isOdd_ppOdd r G.value⟩

end Parisi.PinnedPairing.Proofs
