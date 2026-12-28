module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private def cylRestrict {d : Dim} {L : Side} (n : ℕ) (σ : Config d L) :
    Fin n → Spin (Torus d L) :=
  fun i => σ i.val

private def cylExtend {d : Dim} {L : Side} (n : ℕ) (x : Fin n → Spin (Torus d L)) :
    Config d L :=
  fun j => if h : j < n then x ⟨j, h⟩ else fun _ => false

private lemma cylRestrict_measurable {d : Dim} {L : Side} (n : ℕ) :
    Measurable (cylRestrict (d := d) (L := L) n) :=
  Measurable.of_eval fun i : Fin n => measurable_pi_apply (i : ℕ)

private lemma cylExtend_restrict {d : Dim} {L : Side} (n : ℕ) (σ : Config d L) (i : ℕ)
    (hi : i < n) : cylExtend n (cylRestrict n σ) i = σ i := by
  simp [cylExtend, cylRestrict, hi]

private lemma cylFirst_eq {d : Dim} {L : Side} {n : ℕ} {F : Test d L} (hF : First n F)
    (σ : Config d L) : F σ = F (cylExtend n (cylRestrict n σ)) :=
  hF _ _ fun i hi => (cylExtend_restrict n σ i hi).symm

private lemma cylTuple_measurable {d : Dim} {L : Side} (n : ℕ) (F : Test d L) :
    Measurable (fun x : Fin n → Spin (Torus d L) => F (cylExtend n x)) :=
  measurable_of_countable _

private lemma cylMeasurable {d : Dim} {L : Side} {n : ℕ} {F : Test d L} (hF : First n F) :
    Measurable F := by
  have hEq : F = fun σ => (fun x : Fin n → Spin (Torus d L) => F (cylExtend n x))
      (cylRestrict n σ) :=
    funext fun σ => cylFirst_eq hF σ
  rw [hEq]
  exact (cylTuple_measurable n F).comp (cylRestrict_measurable n)

private lemma cylBounded {d : Dim} {L : Side} {n : ℕ} {F : Test d L} (hF : First n F) :
    ∃ C : ℝ, ∀ σ, ‖F σ‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range
    (fun x : Fin n → Spin (Torus d L) => ‖F (cylExtend n x)‖)).bddAbove
  refine ⟨C, fun σ => ?_⟩
  have h := hC (Set.mem_range_self (cylRestrict n σ))
  rw [cylFirst_eq hF σ]
  exact h

public theorem LCHighCylinder : Parisi.LCHighCylinderStatement := by
  unfold Parisi.LCHighCylinderStatement
  intro d L n F hF
  exact ⟨cylMeasurable hF, cylBounded hF⟩

end Parisi.LocalChain.Proofs
