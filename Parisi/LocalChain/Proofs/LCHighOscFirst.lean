module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem shift_field_apply_congr {d : Dim} {L : Side} (S : Shift d L)
    {σ τ : Config d L} (hu : Parisi.u σ S.a S.a' = Parisi.u τ S.a S.a') (x : Torus d L) :
    S.field σ x = S.field τ x := by
  simp only [Shift.field, highField, raw, hu]

private theorem shift_field_first {d : Dim} {L : Side} (S : Shift d L) (n : ℕ)
    (ha : S.a < n) (ha' : S.a' < n) (σ τ : Config d L) (h : ∀ i < n, σ i = τ i)
    (x : Torus d L) : S.field σ x = S.field τ x := by
  refine shift_field_apply_congr S ?_ x
  funext w
  simp only [Parisi.u, h S.a ha, h S.a' ha']

private theorem swap_first {d : Dim} {L : Side} (n : ℕ) (π : Equiv.Perm (Torus d L))
    (σ τ : Config d L) (h : ∀ i < n, σ i = τ i) :
    ∀ i < n, (fun j => σ j ∘ π) i = (fun j => τ j ∘ π) i := by
  intro i hi
  show σ i ∘ π = τ i ∘ π
  rw [h i hi]

private theorem lcHighChange_first {d : Dim} {L : Side} (S : Shift d L) (n : ℕ)
    (ha : S.a < n) (ha' : S.a' < n) (t x : Torus d L) :
    First n (lcHighChange S.field t x) := by
  intro σ τ h
  simp only [lcHighChange, swapTest]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [shift_field_first S n ha ha' σ τ h x,
    shift_field_first S n ha ha' (fun j => σ j ∘ Equiv.swap y (y + t))
      (fun j => τ j ∘ Equiv.swap y (y + t)) (swap_first n _ σ τ h) x]

public theorem LCHighOscFirst : Parisi.LCHighOscFirstStatement := by
  unfold Parisi.LCHighOscFirstStatement
  intro d L S n ha ha' t x
  exact lcHighChange_first S n ha ha' t x

end Parisi.LocalChain.Proofs

public theorem Parisi.LCHighOscFirst : Parisi.LCHighOscFirstStatement :=
  Parisi.LocalChain.Proofs.LCHighOscFirst
