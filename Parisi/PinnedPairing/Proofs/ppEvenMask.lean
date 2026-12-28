module
public import Parisi.PinnedPairing.Statements.Nodes

namespace Parisi.PinnedPairing.Proofs

open Parisi

variable {d : Dim} {L : Side}

private theorem pin_reflect (B : Finset (Torus d L)) (hB : Parisi.Spatial.symmetricPins B)
    (x : Torus d L) (s : Spin (Torus d L)) :
    (∀ b ∈ B, s (x + (Parisi.Spatial.unit d L - b)) = true) ↔
      (∀ b ∈ B, s (x + b) = true) := by
  constructor
  · intro h b hb
    have hb' := h (Parisi.Spatial.unit d L - b) (hB b hb)
    rwa [sub_sub_cancel] at hb'
  · intro h b hb
    exact h _ (hB b hb)

private theorem mem_pinEvent_move (σ : Parisi.Spatial.Config d L) (x : Torus d L) (j : ℕ) (B : Finset (Torus d L)) :
    Parisi.Spatial.move σ x j ∈ Parisi.pinEvent B ↔ ∀ b ∈ B, σ j (x + b) = true :=
  Iff.rfl

private theorem mem_pinEvent_flip (σ : Parisi.Spatial.Config d L) (x : Torus d L) (j : ℕ)
    (B : Finset (Torus d L)) :
    Parisi.Spatial.move (Parisi.Spatial.flipped σ (x + x + Parisi.Spatial.unit d L)) x j ∈
        Parisi.pinEvent B ↔
      ∀ b ∈ B, σ j (x + (Parisi.Spatial.unit d L - b)) = true := by
  have e : ∀ b : Torus d L, x + x + Parisi.Spatial.unit d L - (x + b) =
      x + (Parisi.Spatial.unit d L - b) := fun b => by abel
  show (∀ b ∈ B, σ j (x + x + Parisi.Spatial.unit d L - (x + b)) = true) ↔ _
  simp only [e]

private theorem ppMask_value_apply (B : Finset (Torus d L)) (k : ℕ) (σ : Parisi.Spatial.Config d L)
    (x : Torus d L) :
    (ppMask B 2 k).value σ x = Parisi.Spatial.hits 2 k B (Parisi.Spatial.move σ x) := by
  simp [ppMask, Parisi.Spatial.Form.value]

private theorem hits_flip (B : Finset (Torus d L)) (hB : Parisi.Spatial.symmetricPins B)
    (k : ℕ) (σ : Parisi.Spatial.Config d L) (x : Torus d L) :
    Parisi.Spatial.hits 2 k B
        (Parisi.Spatial.move (Parisi.Spatial.flipped σ (x + x + Parisi.Spatial.unit d L)) x) =
      Parisi.Spatial.hits 2 k B (Parisi.Spatial.move σ x) := by
  have hslot : ∀ j : ℕ,
      Parisi.Spatial.move (Parisi.Spatial.flipped σ (x + x + Parisi.Spatial.unit d L)) x j ∈
          Parisi.pinEvent B ↔
        Parisi.Spatial.move σ x j ∈ Parisi.pinEvent B := by
    intro j
    rw [mem_pinEvent_flip, mem_pinEvent_move]
    exact pin_reflect B hB x (σ j)
  have hiff : ((∀ j < 2, Parisi.Spatial.move
          (Parisi.Spatial.flipped σ (x + x + Parisi.Spatial.unit d L)) x j ∈ Parisi.pinEvent B) ∧
        ∀ j < k, Parisi.Spatial.move
          (Parisi.Spatial.flipped σ (x + x + Parisi.Spatial.unit d L)) x (2 + j) ∉
            Parisi.pinEvent B) ↔
      ((∀ j < 2, Parisi.Spatial.move σ x j ∈ Parisi.pinEvent B) ∧
        ∀ j < k, Parisi.Spatial.move σ x (2 + j) ∉ Parisi.pinEvent B) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun j hj => (hslot j).1 (h1 j hj),
        fun j hj hm => h2 j hj ((hslot (2 + j)).2 hm)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun j hj => (hslot j).2 (h1 j hj),
        fun j hj hm => h2 j hj ((hslot (2 + j)).1 hm)⟩
  simp only [Parisi.Spatial.hits]
  congr 1
  exact propext hiff

public theorem ppEvenMask : Parisi.ppEvenMaskStatement := by
  intro d L B k hnear hsym hunit hat
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha
    simp only [ppMask, List.mem_singleton] at ha
    subst ha
    exact ⟨hunit, hat, le_refl _, hnear⟩
  · have hmass : (ppMask B 2 k).mass = 1 := by
      simp [ppMask, Parisi.Spatial.Form.mass]
    rw [hmass]
  · intro σ x
    rw [ppMask_value_apply, ppMask_value_apply]
    exact hits_flip B hsym k σ x

end Parisi.PinnedPairing.Proofs
