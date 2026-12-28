module
public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem LCOddFull_pull_agree {d : Dim} {L : Side} (n : ℕ)
    (Z : Finset (Torus d L)) (F : Test d L) (hF : AtSites n Z F)
    (τ : Config d L) (f g : Torus d L → Torus d L) (h : ∀ x ∈ Z, f x = g x) :
    F (LCOddPull f τ) = F (LCOddPull g τ) := by
  refine hF _ _ (fun i _ x hx => ?_)
  show τ i (f x) = τ i (g x)
  rw [h x hx]

private theorem LCOddFull_D_involutive {d : Dim} {L : Side} (r x : Torus d L) :
    LCOddD r (LCOddD r x) = x := by
  unfold LCOddD
  exact sub_sub_cancel r x

private theorem LCOddFull_P_eq_D {d : Dim} {L : Side} (r : Torus d L)
    (U : Finset (Torus d L)) (x : Torus d L) (hx : x ∈ U) :
    LCOddP r U x = LCOddD r x := by
  have hc : x ∈ U ∨ LCOddD r x ∈ U := Or.inl hx
  unfold LCOddP
  simp only [hc, ite_true]

private theorem LCOddFull_D_P_eq_id {d : Dim} {L : Side} (r : Torus d L)
    (U : Finset (Torus d L)) (x : Torus d L) (hx : x ∈ U) :
    (LCOddD r ∘ LCOddP r U) x = id x := by
  show LCOddD r (LCOddP r U x) = x
  rw [LCOddFull_P_eq_D r U x hx]
  exact LCOddFull_D_involutive r x

public theorem LCOddFull : Parisi.LCOddFullStatement := by
  unfold Parisi.LCOddFullStatement
  intro d L n a r hA hmv
  funext σ y
  unfold LCOddPart LCOddHalf LCOddValue
  have h1 : a.test (LCOddPull (LCOddP r a.offsets) (move σ y)) =
      a.test (LCOddPull (LCOddD r) (move σ y)) :=
    LCOddFull_pull_agree n a.offsets a.test hA (move σ y) _ _
      (fun x hx => LCOddFull_P_eq_D r a.offsets x hx)
  have h2 : a.test (LCOddPull (LCOddD r ∘ LCOddP r a.offsets) (move σ y)) =
      a.test (move σ y) :=
    LCOddFull_pull_agree n a.offsets a.test hA (move σ y) _ id
      (fun x hx => LCOddFull_D_P_eq_id r a.offsets x hx)
  have h3 : a.test (LCOddPull id (move σ y)) = a.test (move σ y) := rfl
  rw [Function.comp_id, h1, h2, h3, hmv σ y]
  ring

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddFull : Parisi.LCOddFullStatement :=
  Parisi.LocalChain.Proofs.LCOddFull
