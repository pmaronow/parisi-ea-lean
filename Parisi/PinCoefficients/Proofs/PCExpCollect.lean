module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.PC

open scoped Classical

variable {d : Dim} {L : Side}

private theorem mem_box_iff' {B : Finset (Torus d L)} (q : ℕ) (β : B → ℕ) :
    β ∈ box B q ↔ (∑ x, β x) ≤ q := by
  unfold box
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun x => ?_, h⟩⟩
  have hx : β x ≤ ∑ y, β y :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  omega

private theorem term_split' {B : Finset (Torus d L)} {j : ℕ} (q : ℕ) (s : B → ℝ) (v : ℝ)
    (c : Finset (Torus d L) → ℝ) (A : Finset (Torus d L)) (D : ExpList B j) :
    (∑ β ∈ box B q, mono β s * (if expIdx B A D = β then expWeight B v c D else 0)) +
      (if q < ∑ x, expIdx B A D x then expTerm B s v c A D else 0) =
      expTerm B s v c A D := by
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
  by_cases h : q < ∑ x, expIdx B A D x
  · have hn : expIdx B A D ∉ box B q := fun hm =>
      absurd ((mem_box_iff' q _).1 hm) (not_le.mpr h)
    simp only [hn, h, ↓reduceIte, zero_add]
  · have hm : expIdx B A D ∈ box B q := (mem_box_iff' q _).2 (not_lt.mp h)
    simp only [hm, h, ↓reduceIte, add_zero]
    unfold expTerm
    ring

public theorem PCExpCollect : Parisi.PCExpCollectStatement := by
  intro d L B q n c s C hC
  have hbox : ∑ β ∈ box B q, mono β s * C β =
      ∑ β ∈ box B q, mono β s * expFiber B q n c β :=
    Finset.sum_congr rfl fun β hβ => by rw [hC β ((mem_box_iff' q β).1 hβ)]
  have hexp : ∑ β ∈ box B q, mono β s * expFiber B q n c β =
      ∑ β ∈ box B q, ∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D : ExpList B j,
        mono β s * (if expIdx B A D = β then expWeight B (n A) c D else 0) := by
    simp only [expFiber, Finset.mul_sum]
  have hswap : ∑ β ∈ box B q, ∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D : ExpList B j,
        mono β s * (if expIdx B A D = β then expWeight B (n A) c D else 0) =
      ∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D : ExpList B j, ∑ β ∈ box B q,
        mono β s * (if expIdx B A D = β then expWeight B (n A) c D else 0) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    exact Finset.sum_comm
  rw [hbox, hexp, hswap]
  unfold expHigh
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D _ => ?_
  exact (term_split' q s (n A) c A D).symm

end Parisi.PinCoefficients.Proofs
