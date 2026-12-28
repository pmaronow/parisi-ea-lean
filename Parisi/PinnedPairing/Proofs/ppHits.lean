module
public import Parisi.PinnedPairing.Statements.Nodes

namespace Parisi.PinnedPairing.Proofs

open Parisi

private theorem pp_pin_congr {d : Dim} {L : Side} {B : Finset (Torus d L)}
    {s t : Spin (Torus d L)} (h : ∀ x ∈ B, s x = t x) :
    s ∈ pinEvent B ↔ t ∈ pinEvent B := by
  unfold pinEvent
  show (∀ x ∈ B, s x = true) ↔ (∀ x ∈ B, t x = true)
  constructor
  · intro hs x hx
    rw [← h x hx]
    exact hs x hx
  · intro ht x hx
    rw [h x hx]
    exact ht x hx

private theorem pp_hits_congr {d : Dim} {L : Side} (B : Finset (Torus d L)) (n k : ℕ)
    {σ τ : Spatial.Config d L} (h : ∀ i < n + k, ∀ x ∈ B, σ i x = τ i x) :
    Spatial.hits n k B σ = Spatial.hits n k B τ := by
  have hA : ∀ j < n, (σ j ∈ pinEvent B ↔ τ j ∈ pinEvent B) := fun j hj =>
    pp_pin_congr (s := σ j) (t := τ j) fun x hx => h j (by omega) x hx
  have hB : ∀ j < k, (σ (n + j) ∈ pinEvent B ↔ τ (n + j) ∈ pinEvent B) := fun j hj =>
    pp_pin_congr (s := σ (n + j)) (t := τ (n + j)) fun x hx => h (n + j) (by omega) x hx
  have h1 : (∀ j < n, σ j ∈ pinEvent B) ↔ (∀ j < n, τ j ∈ pinEvent B) :=
    ⟨fun H j hj => (hA j hj).1 (H j hj), fun H j hj => (hA j hj).2 (H j hj)⟩
  have h2 : (∀ j < k, σ (n + j) ∉ pinEvent B) ↔ (∀ j < k, τ (n + j) ∉ pinEvent B) :=
    ⟨fun H j hj hm => H j hj ((hB j hj).2 hm), fun H j hj hm => H j hj ((hB j hj).1 hm)⟩
  have hPiff := and_congr h1 h2
  simp only [Spatial.hits]
  split_ifs with hs ht ht2
  · rfl
  · exact absurd (hPiff.1 hs) ht
  · exact absurd (hPiff.2 ht2) hs
  · rfl

public theorem ppHits : Parisi.ppHitsStatement := by
  unfold Parisi.ppHitsStatement
  intro d L B n k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    simp only [Spatial.hits]
    split_ifs <;> norm_num
  · intro σ τ h
    exact pp_hits_congr B n k h
  · intro σ
    simp only [Spatial.hits]
    split_ifs <;> norm_num
  · intro σ x
    simp [Parisi.ppMask, Parisi.Spatial.Form.value]

end Parisi.PinnedPairing.Proofs
