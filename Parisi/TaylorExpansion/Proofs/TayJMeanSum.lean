module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private lemma first_mono {d : Dim} {L : Side} {k k' : ℕ} {F : Test d L}
    (h : First k F) (hk : k ≤ k') : First k' F := by
  unfold First at *
  intro σ τ hστ
  exact h σ τ (fun i hi => hστ i (lt_of_lt_of_le hi hk))

private lemma term_first {d : Dim} {L : Side} (p : Parameters) (x s : Torus d L)
    (n m : ℕ) (U : Test d L)
    (hU : ∀ j, First (n+2*j) (fun σ => U σ * tayJPower p.t x s j n σ))
    (j : ℕ) (hj : j ∈ Finset.range (2*m)) :
    First (n+4*m) (fun σ => U σ * tayJPower p.t x s j n σ) := by
  have hj' : j < 2*m := Finset.mem_range.mp hj
  exact first_mono (hU j) (by omega)

private lemma poly_first {d : Dim} {L : Side} (p : Parameters) (x s : Torus d L)
    (n m : ℕ) (W : TayWords) (U : Test d L) (hm : 4 ≤ m)
    (hW : tayJRepresents p.t n m W)
    (hU : ∀ j, First (n+2*j) (fun σ => U σ * tayJPower p.t x s j n σ)) :
    First (n+4*m) (fun σ => U σ * tayPoly W x s σ) := by
  unfold First at *
  intro σ τ h
  show U σ * tayPoly W x s σ = U τ * tayPoly W x s τ
  rw [hW d L x s σ, hW d L x s τ, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hlt : l < 2*m - 1 := Finset.mem_range.mp hl
  have hfirst : U σ * tayJPower p.t x s (l+1) n σ = U τ * tayJPower p.t x s (l+1) n τ :=
    hU (l+1) σ τ (fun i hi => h i (by omega))
  rw [← mul_div_assoc, ← mul_div_assoc, hfirst]

private lemma pointwise_identity {d : Dim} {L : Side} (p : Parameters) (x s : Torus d L)
    (n m : ℕ) (W : TayWords) (U : Test d L) (hm : 4 ≤ m)
    (hW : tayJRepresents p.t n m W) (σ : Config d L) :
    U σ + U σ * tayPoly W x s σ =
      ∑ j ∈ Finset.range (2*m),
        ((j.factorial : ℝ))⁻¹ * (U σ * tayJPower p.t x s j n σ) := by
  obtain ⟨k, hk⟩ : ∃ k, 2*m = k + 1 := ⟨2*m-1, by omega⟩
  have hk' : 2*m-1 = k := by omega
  rw [hW d L x s σ, hk', hk, Finset.sum_range_succ', Finset.mul_sum]
  have h0 : tayJPower p.t x s 0 n σ = 1 := rfl
  have hterm : ∑ l ∈ Finset.range k,
        U σ * (tayJPower p.t x s (l+1) n σ / ((l+1).factorial : ℝ))
      = ∑ j ∈ Finset.range k,
        ((j+1).factorial : ℝ)⁻¹ * (U σ * tayJPower p.t x s (j+1) n σ) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hterm, h0, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, mul_one]
  ring

public theorem TayJMeanSum : Parisi.TayJMeanSumStatement := by
  intro p d L hL i B x s m n W hm hW U hU
  obtain ⟨E, hE, -⟩ := hL i B (n + 4*m)

  have h0 : (fun σ => U σ * tayJPower p.t x s 0 n σ) = U := by
    funext σ
    simp [tayJPower]
  have hU' : First (n+4*m) U := by
    have h := hU 0
    rw [h0] at h
    exact first_mono h (by omega)
  have hA : ∀ j ∈ Finset.range (2*m),
      First (n+4*m) (fun σ => U σ * tayJPower p.t x s j n σ) :=
    fun j hj => term_first p x s n m U hU j hj
  have hQ : First (n+4*m) (fun σ => U σ * tayPoly W x s σ) :=
    poly_first p x s n m W U hm hW hU
  have hfun : (∑ j ∈ Finset.range (2*m),
      ((j.factorial : ℝ))⁻¹ • (fun σ => U σ * tayJPower p.t x s j n σ))
        = U + (fun σ => U σ * tayPoly W x s σ) := by
    funext σ
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    exact (pointwise_identity p x s n m W U hm hW σ).symm
  calc ∑ j ∈ Finset.range (2*m),
        expect p i B (fun σ => U σ * tayJPower p.t x s j n σ) / (j.factorial : ℝ)
      = ∑ j ∈ Finset.range (2*m),
          E (((j.factorial : ℝ))⁻¹ • (fun σ => U σ * tayJPower p.t x s j n σ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_smul, hE _ (hA j hj), smul_eq_mul, div_eq_inv_mul]
    _ = E (∑ j ∈ Finset.range (2*m),
          ((j.factorial : ℝ))⁻¹ • (fun σ => U σ * tayJPower p.t x s j n σ)) := by
        rw [map_sum]
    _ = E (U + (fun σ => U σ * tayPoly W x s σ)) := by rw [hfun]
    _ = E U + E (fun σ => U σ * tayPoly W x s σ) := map_add _ _ _
    _ = expect p i B U + expect p i B (fun σ => U σ * tayPoly W x s σ) := by
        rw [hE U hU', hE _ hQ]

end Parisi.TaylorExpansion.Proofs
