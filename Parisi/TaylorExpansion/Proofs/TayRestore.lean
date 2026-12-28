module
public import Parisi.TaylorExpansion.Statements.Errors

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

private theorem sum_expect_eq {d : Dim} {L : Side} {ι : Type}
    (φ : Parisi.Spatial.Test d L → ℝ) (E : Parisi.Spatial.Test d L →ₗ[ℝ] ℝ) (q : ℕ)
    (hE : ∀ U : Parisi.Spatial.Test d L, Parisi.Spatial.First q U → E U = φ U)
    (s : Finset ι) (g : ι → Parisi.Spatial.Test d L)
    (hg : ∀ j ∈ s, Parisi.Spatial.First q (g j)) :
    ∑ j ∈ s, φ (g j) = φ (fun σ => ∑ j ∈ s, g j σ) := by
  have hsum : Parisi.Spatial.First q (∑ j ∈ s, g j) := by
    intro σ τ hστ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj => hg j hj σ τ hστ
  have hfun : (∑ j ∈ s, g j) = fun σ => ∑ j ∈ s, g j σ := by
    funext σ
    exact Finset.sum_apply σ s g
  calc ∑ j ∈ s, φ (g j) = ∑ j ∈ s, E (g j) :=
        Finset.sum_congr rfl fun j hj => (hE _ (hg j hj)).symm
    _ = E (∑ j ∈ s, g j) := (map_sum E g s).symm
    _ = φ (∑ j ∈ s, g j) := hE _ hsum
    _ = φ (fun σ => ∑ j ∈ s, g j σ) := by rw [hfun]

public theorem TayRestore : Parisi.TayRestoreStatement := by
  unfold Parisi.TayRestoreStatement
  intro p d L hlin i B N F P b s q hmiss _ _
  unfold Parisi.tayLinear at hlin
  unfold Parisi.tayMissFirst at hmiss
  choose E hE using fun x : Torus d L => hlin i (shiftPins x B) q
  have key : ∀ x : Torus d L,
      ∑ y, Parisi.tayColumnSum p i B N F P b s x y =
        -(∑ y, expect p i (shiftPins x B)
            (fun σ => interaction N F.value x y σ * P.value σ y))
          - (∑ y, expect p i (shiftPins x B)
            (fun σ => interaction N F.value x y σ
              - oneSwap b s y (interaction N F.value x y) σ))
          + expect p i (shiftPins x B) (fun σ => Parisi.tayBad B N F P b s σ x) := by
    intro x
    have hC : ∑ y, expect p i (shiftPins x B) (Parisi.tayMiss B N F P b s x y) =
        expect p i (shiftPins x B) (fun σ => Parisi.tayBad B N F P b s σ x) :=
      sum_expect_eq (expect p i (shiftPins x B)) (E x) q (hE x).1 Finset.univ
        (fun y => Parisi.tayMiss B N F P b s x y) (fun y _ => hmiss x y)
    unfold Parisi.tayColumnSum
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hC]
  simp only [key]
  unfold Parisi.tayMain Parisi.Spatial.exchange Parisi.tayAverage Parisi.mean
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

end Parisi.TaylorExpansion.Proofs
