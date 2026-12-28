module
public import Parisi.AuxPath.Statements.Levels

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem sign_mul_sign_aux (s : Bool) : Parisi.sign s * Parisi.sign s = 1 := by
  unfold Parisi.sign
  cases s <;> norm_num

private theorem sum_identity_mul_identity_aux (x y : Torus d L) :
    ∑ i : Torus d L, identity d L i x * identity d L i y = identity d L x y := by
  rw [Finset.sum_eq_single x]
  · simp [identity]
  · intro i _ hi
    simp [identity, hi]
  · intro h
    exact absurd (Finset.mem_univ x) h

private theorem sum_complement_aux (D : Mat d L) (hsym : ∀ x y, D x y = D y x)
    (hidem : mul D D = D) (x y : Torus d L) :
    ∑ i : Torus d L, (identity d L i x - D i x) * (identity d L i y - D i y)
      = identity d L x y - D x y := by
  have hDD : ∑ i : Torus d L, D i x * D i y = D x y := by
    have h := congrFun (congrFun hidem x) y
    unfold mul at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [hsym i x]
  have hL : ∑ i : Torus d L, identity d L i x * D i y = D x y := by
    rw [Finset.sum_eq_single x]
    · simp [identity]
    · intro i _ hi
      simp [identity, hi]
    · intro h
      exact absurd (Finset.mem_univ x) h
  have hR : ∑ i : Torus d L, D i x * identity d L i y = D y x := by
    rw [Finset.sum_eq_single y]
    · simp [identity]
    · intro i _ hi
      simp [identity, hi]
    · intro h
      exact absurd (Finset.mem_univ y) h
  have hI := sum_identity_mul_identity_aux (d := d) (L := L) x y
  have h1 : ∀ i : Torus d L,
      (identity d L i x - D i x) * (identity d L i y - D i y)
        = identity d L i x * identity d L i y - identity d L i x * D i y
          - D i x * identity d L i y + D i x * D i y :=
    fun i => by ring
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hI, hL, hR, hDD]
  have := hsym y x
  linarith

private theorem projectedTrace_eq_aux (σ : Spin (Torus d L)) (M : Mat d L)
    (hsym : ∀ x y, centered d L x y = centered d L y x) :
    projectedTrace σ M = ∑ x : Torus d L, ∑ y : Torus d L,
      (Parisi.sign (σ x) * Parisi.sign (σ y) * M x y) * centered d L x y := by
  unfold projectedTrace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hsym y x]
  ring

private theorem diag_weight_aux (σ : Spin (Torus d L)) (M : Mat d L) :
    ∑ x : Torus d L, ∑ y : Torus d L,
      (Parisi.sign (σ x) * Parisi.sign (σ y) * M x y) * identity d L x y
        = ∑ x : Torus d L, M x x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp [identity, sign_mul_sign_aux]
  · intro y _ hy
    simp [identity, Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ x) h

private theorem rhs_expand_aux (σ : Spin (Torus d L)) (M : Mat d L)
    (hsym : ∀ x y, centered d L x y = centered d L y x)
    (hidem : mul (centered d L) (centered d L) = centered d L) :
    ∑ i : Torus d L,
        ip (signedVec σ (fun l => identity d L i l - centered d L i l))
          (act M (signedVec σ (fun l => identity d L i l - centered d L i l)))
      = ∑ x : Torus d L, ∑ y : Torus d L,
          (Parisi.sign (σ x) * Parisi.sign (σ y) * M x y)
            * (identity d L x y - centered d L x y) := by
  simp only [ip, act, signedVec]
  have expand : ∀ i x : Torus d L,
      (Parisi.sign (σ x) * (identity d L i x - centered d L i x))
          * ∑ y : Torus d L, M x y * (Parisi.sign (σ y) * (identity d L i y - centered d L i y))
        = ∑ y : Torus d L, (Parisi.sign (σ x) * Parisi.sign (σ y) * M x y)
            * ((identity d L i x - centered d L i x) * (identity d L i y - centered d L i y)) := by
    intro i x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, sum_complement_aux (centered d L) hsym hidem x y]

private theorem auxPathComplement_aux (d : Dim) (L : Side) (hS : SpectrumFacts d L)
    (M : Mat d L) (σ : Cube d L) :
    let A := fun i l => identity d L i l - centered d L i l
    (∑ i, M i i) - projectedTrace σ M =
      ∑ i, ip (signedVec σ (A i)) (act M (signedVec σ (A i))) := by
  obtain ⟨-, -, -, -, -, hD, -⟩ := hS
  obtain ⟨hsym, hidem, -, -, -, -⟩ := hD
  dsimp only
  rw [rhs_expand_aux σ M hsym hidem, projectedTrace_eq_aux σ M hsym]
  simp only [mul_sub, Finset.sum_sub_distrib, diag_weight_aux σ M]

public theorem auxPathComplement : Parisi.auxPathComplementStatement := by
  intro d L hS M σ
  exact auxPathComplement_aux d L hS M σ

end Parisi.AuxPath.Proofs
