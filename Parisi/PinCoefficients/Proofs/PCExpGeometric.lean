module
public import Parisi.PinCoefficients.Statements.Expansion

open scoped Classical

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.Spatial Parisi.PC

variable {d : Dim} {L : Side}

private theorem pcg_split_empty (B : Finset (Torus d L)) (g : Finset (Torus d L) → ℝ) :
    (∑ A ∈ B.powerset, g A) = g ∅ + ∑ x : NonemptyPart B, g x.val := by
  rw [← Finset.add_sum_erase B.powerset g (Finset.empty_mem_powerset B)]
  congr 1
  have h : ∀ A : Finset (Torus d L), A ∈ B.powerset.erase ∅ ↔ (A ⊆ B ∧ A.Nonempty) := by
    intro A
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    exact and_comm
  exact Finset.sum_subtype (B.powerset.erase ∅) h g

private theorem pcg_expPart_empty (B : Finset (Torus d L)) (s : B → ℝ) :
    expPart B s ∅ = 1 := by
  simp [expPart]

private theorem pcg_expPoly_split (B : Finset (Torus d L)) (c : Finset (Torus d L) → ℝ)
    (s : B → ℝ) (hc : c ∅ = 1) (R : ℝ)
    (hR : R = ∑ x : NonemptyPart B, -(c x.val * expPart B s x.val)) :
    expPoly B c s = 1 - R := by
  unfold expPoly
  rw [pcg_split_empty B (fun A => c A * expPart B s A), hR, Finset.sum_neg_distrib]
  simp only [hc, pcg_expPart_empty, one_mul]
  ring

private theorem pcg_sum_expTerm (B : Finset (Torus d L)) (s : B → ℝ)
    (c : Finset (Torus d L) → ℝ) (R : ℝ)
    (hR : R = ∑ x : NonemptyPart B, -(c x.val * expPart B s x.val))
    (hmono : ∀ (j : ℕ) (A : Finset (Torus d L)) (D : ExpList B j),
      mono (expIdx B A D) s = expPart B s A * ∏ l, expPart B s (D l).val)
    (v : ℝ) (A : Finset (Torus d L)) (j : ℕ) :
    (∑ D : ExpList B j, expTerm B s v c A D) = v * expPart B s A * R ^ j := by
  rw [hR, Fintype.sum_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  simp only [expTerm, expWeight, hmono j A D, Finset.prod_neg, Finset.prod_mul_distrib,
    Finset.card_univ, Fintype.card_fin]
  ring

public theorem PCExpGeometric : Parisi.PCExpGeometricStatement := by
  unfold Parisi.PCExpGeometricStatement
  intro d L B q n c s f hc hfe hmono
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ x : NonemptyPart B, -(c x.val * expPart B s x.val) :=
    ⟨_, rfl⟩
  have hpoly : expPoly B c s = 1 - R := pcg_expPoly_split B c s hc R hR
  have h1 : f * (1 - R) = expPoly B n s := by
    rw [← hpoly]
    exact hfe
  have h2 : (1 - R) * (∑ i ∈ Finset.range (q+1), R ^ i) = 1 - R ^ (q+1) :=
    mul_neg_geom_sum R (q+1)
  have hT : ∀ j : ℕ, (∑ A ∈ B.powerset, ∑ D : ExpList B j, expTerm B s (n A) c A D)
      = expPoly B n s * R ^ j := by
    intro j
    have hA : ∀ A ∈ B.powerset, (∑ D : ExpList B j, expTerm B s (n A) c A D)
        = n A * expPart B s A * R ^ j :=
      fun A _ => pcg_sum_expTerm B s c R hR hmono (n A) A j
    rw [Finset.sum_congr rfl hA]
    unfold expPoly
    rw [Finset.sum_mul]
  have hres : expResidual B q f c s = f * R ^ (q+1) := by
    unfold expResidual
    rw [pcg_sum_expTerm B s c R hR hmono f ∅ (q+1), pcg_expPart_empty, mul_one]
  rw [hres]
  simp only [hT]
  rw [← Finset.mul_sum]
  linear_combination (∑ i ∈ Finset.range (q+1), R ^ i) * h1 - f * h2

end Parisi.PinCoefficients.Proofs
