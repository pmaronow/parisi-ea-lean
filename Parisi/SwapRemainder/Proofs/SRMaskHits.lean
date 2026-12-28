module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

open Parisi Parisi.Spatial

private theorem srmask_pin_congr {V : Type} (S : Finset V) (σ τ : Spin V)
    (h : ∀ z ∈ S, σ z = τ z) : σ ∈ pinEvent S ↔ τ ∈ pinEvent S := by
  change (∀ z ∈ S, σ z = true) ↔ (∀ z ∈ S, τ z = true)
  constructor
  · intro H z hz
    rw [← h z hz]
    exact H z hz
  · intro H z hz
    rw [h z hz]
    exact H z hz

private theorem srmask_hits_congr {d : Dim} {L : Side} (n k : ℕ) (S : Finset (Torus d L))
    (σ τ : Config d L)
    (h₁ : ∀ j < n, σ j ∈ pinEvent S ↔ τ j ∈ pinEvent S)
    (h₂ : ∀ j < k, σ (n+j) ∈ pinEvent S ↔ τ (n+j) ∈ pinEvent S) :
    Spatial.hits n k S σ = Spatial.hits n k S τ := by
  have c1 : (∀ j < n, σ j ∈ pinEvent S) ↔ (∀ j < n, τ j ∈ pinEvent S) :=
    ⟨fun H j hj => (h₁ j hj).1 (H j hj), fun H j hj => (h₁ j hj).2 (H j hj)⟩
  have c2 : (∀ j < k, σ (n+j) ∉ pinEvent S) ↔ (∀ j < k, τ (n+j) ∉ pinEvent S) :=
    ⟨fun H j hj hm => H j hj ((h₂ j hj).2 hm), fun H j hj hm => H j hj ((h₂ j hj).1 hm)⟩
  dsimp only [Spatial.hits]
  by_cases ha : (∀ j < n, σ j ∈ pinEvent S) ∧ (∀ j < k, σ (n+j) ∉ pinEvent S)
  · have hb : (∀ j < n, τ j ∈ pinEvent S) ∧ (∀ j < k, τ (n+j) ∉ pinEvent S) :=
      ⟨c1.1 ha.1, c2.1 ha.2⟩
    split_ifs
    rfl
  · have hb : ¬ ((∀ j < n, τ j ∈ pinEvent S) ∧ (∀ j < k, τ (n+j) ∉ pinEvent S)) :=
      fun hb => ha ⟨c1.2 hb.1, c2.2 hb.2⟩
    split_ifs
    rfl

private theorem srmask_first {d : Dim} {L : Side} (n k : ℕ) (B : Finset (Torus d L))
    (x : Torus d L) : Spatial.First (n+k) (fun σ => sRHits n k B σ x) := by
  intro σ τ h
  show Spatial.hits n k (shiftPins x B) σ = Spatial.hits n k (shiftPins x B) τ
  apply srmask_hits_congr
  · intro j hj
    rw [h j (by omega)]
  · intro j hj
    rw [h (n+j) (by omega)]

private theorem srmask_stable_aux {d : Dim} {L : Side} (n k : ℕ) (B : Finset (Torus d L))
    (b s : Torus d L) (sw : Bool) (σ : Config d L) (x y : Torus d L)
    (h : ¬ sRMaskBad B b s x y) :
    sRHits n k B (sRMaskMove sw b s y σ) x = sRHits n k B σ x := by
  cases sw with
  | false => rfl
  | true =>
    have hP : y+b ∉ shiftPins x B := fun hm => h (Or.inl hm)
    have hQ : y+b+s ∉ shiftPins x B := fun hm => h (Or.inr hm)
    have hmv : ∀ j z, z ∈ shiftPins x B → sRMaskMove true b s y σ j z = σ j z := by
      intro j z hz
      have hPz : z ≠ y+b := fun e => hP (by rw [← e]; exact hz)
      have hQz : z ≠ y+b+s := fun e => hQ (by rw [← e]; exact hz)
      show σ j (Equiv.swap (y+b) (y+b+s) z) = σ j z
      rw [Equiv.swap_apply_of_ne_of_ne hPz hQz]
    show Spatial.hits n k (shiftPins x B) (sRMaskMove true b s y σ)
      = Spatial.hits n k (shiftPins x B) σ
    apply srmask_hits_congr
    · intro j _
      exact srmask_pin_congr _ _ _ (fun z hz => hmv j z hz)
    · intro j _
      exact srmask_pin_congr _ _ _ (fun z hz => hmv (n+j) z hz)

public theorem SRMaskHits : Parisi.SRMaskHitsStatement := by
  intro d L B n k b s
  refine ⟨?_, ?_⟩
  · intro x
    exact srmask_first n k B x
  · intro sw σ x y h
    exact srmask_stable_aux n k B b s sw σ x y h

end Parisi.SwapRemainder.Proofs
