module
public import Parisi.AuxPath.Statements.Levels

namespace Parisi.AuxPath.Proofs

private theorem twist_shift {d : Parisi.Dim} {L : Parisi.Side}
    (x v : Parisi.Torus d L → ℝ) (t : ℝ) (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.Spatial.twist (fun _ => 1) (x + t • v) σ =
      Parisi.Spatial.twist (fun _ => 1) x σ + t * Parisi.AuxPath.direction v σ := by
  unfold Parisi.Spatial.twist Parisi.AuxPath.direction Parisi.AuxPath.site
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  ring

private theorem backward_shift {d : Parisi.Dim} {L : Parisi.Side}
    (H : Parisi.Spin (Parisi.Torus d L) → ℝ) (v : Parisi.Torus d L → ℝ) (t : ℝ) :
    ∀ (j : ℕ) (x : Parisi.Torus d L → ℝ),
      Parisi.Spatial.backward (fun σ => H σ + t * Parisi.AuxPath.direction v σ) 1 j x =
        Parisi.Spatial.backward H 1 j (x + t • v) := by
  intro j
  induction j with
  | zero =>
    intro x
    simp only [Parisi.Spatial.backward]
    congr 1
    unfold Parisi.partition
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    congr 1
    rw [twist_shift]
    ring
  | succ j ih =>
    intro x
    have hvec : ∀ y : Parisi.Torus d L → ℝ,
        Parisi.Spatial.backward (fun σ => H σ + t * Parisi.AuxPath.direction v σ) 1 j
            (fun a => x a + 1 * Real.sqrt (Parisi.Spatial.delta d) * y a) =
          Parisi.Spatial.backward H 1 j
            (fun a => (x + t • v) a + 1 * Real.sqrt (Parisi.Spatial.delta d) * y a) := by
      intro y
      rw [ih]
      congr 1
      funext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Parisi.Spatial.backward, hvec]

public theorem auxPathMove : Parisi.auxPathMoveStatement := by
  intro d L H v j x
  funext t
  unfold Parisi.AuxPath.spinLine
  exact backward_shift H v t j x

end Parisi.AuxPath.Proofs
