module

public import Parisi.Brascamp.Statements.Energy

namespace Parisi.Brascamp.Proofs

private theorem blCoords_apply_enum {I : Type} {n : ℕ} (e : Fin n ≃ I) (v : Fin n → ℝ)
    (i : Fin n) : Parisi.blCoords e v (e i) = v i := by
  unfold Parisi.blCoords
  exact Equiv.piCongrLeft_apply_apply (fun _ : I => ℝ) e v i

private theorem blCoords_eq_sum {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (e : Fin n ≃ I) (v : Fin n → ℝ) :
    Parisi.blCoords e v = ∑ i, v i • (Pi.single (e i) (1 : ℝ) : I → ℝ) := by
  funext k
  obtain ⟨i, rfl⟩ := e.surjective k
  rw [blCoords_apply_enum, Finset.sum_apply]
  simp [Pi.single_apply, e.injective.eq_iff]

private theorem sqNorm_blCoords {I : Type} [Fintype I] {n : ℕ}
    (e : Fin n ≃ I) (v : Fin n → ℝ) :
    Parisi.Local.sqNorm (Parisi.blCoords e v) = Parisi.Local.sqNorm v := by
  unfold Parisi.Local.sqNorm
  rw [← Equiv.sum_comp e (fun k => Parisi.blCoords e v k ^ 2)]
  simp only [blCoords_apply_enum]

public theorem blForm : Parisi.blFormStatement := by
  intro I _ _ n e B H hH v
  refine ⟨sqNorm_blCoords e v, ?_⟩
  rw [blCoords_eq_sum e v]
  simp [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hH a b]
  ring

end Parisi.Brascamp.Proofs
