module
public import Parisi.AuxPath.Statements.Sampling

namespace Parisi.AuxPath.Proofs

theorem exponent_eq_aux (d : Parisi.Dim) :
    (fun i : Fin (Parisi.Spatial.depth d) =>
      Parisi.AuxPath.m d (Parisi.Spatial.depth d - i.val)) =
      Parisi.Spatial.exponent d := by
  funext i
  have hi : i.val ≤ Parisi.Spatial.depth d := le_of_lt i.isLt
  have hl : (Parisi.Spatial.levels d : ℝ) = (Parisi.Spatial.depth d : ℝ) + 1 := by
    simp only [Parisi.Spatial.levels, Nat.cast_add, Nat.cast_one]
  unfold Parisi.AuxPath.m Parisi.Spatial.exponent
  rw [Nat.cast_sub hi, hl]
  congr 1
  ring

theorem partition_pos_aux {d : Parisi.Dim} {L : Parisi.Side}
    (E : Parisi.Spin (Parisi.Torus d L) → ℝ) : 0 < Parisi.partition E := by
  unfold Parisi.partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _)
    ⟨(fun _ => false : Parisi.Spin (Parisi.Torus d L)), Finset.mem_univ _⟩

theorem twist_posAt_aux {d : Parisi.Dim} {L : Parisi.Side} (s : ℝ)
    (τ : Parisi.Spatial.Tree d L) (α : Parisi.Spatial.Leaves d)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.Spatial.twist (fun _ => (1 : ℝ))
        (Parisi.AuxPath.posAt s 0 (Parisi.Cascade.pathMarks α τ.2)
          (Parisi.Spatial.depth d)) σ =
      Parisi.Spatial.twist (fun _ => s) (Parisi.Spatial.leafField τ α) σ := by
  unfold Parisi.Spatial.twist Parisi.AuxPath.posAt Parisi.Spatial.leafField
    Parisi.Spatial.pathAt
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.zero_apply, zero_add, one_mul]
  ring

theorem energy_eq_aux {d : Parisi.Dim} {L : Parisi.Side}
    (H : Parisi.AuxPath.Cube d L → ℝ) (s t : ℝ)
    (F : Parisi.AuxPath.Pay d L (Parisi.Spatial.depth d))
    (τ : Parisi.Spatial.Tree d L) (α : Parisi.Spatial.Leaves d)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.AuxPath.endEnergy H
        (Parisi.AuxPath.posAt s 0 (Parisi.Cascade.pathMarks α τ.2)
          (Parisi.Spatial.depth d)) σ +
      t * F (Parisi.Cascade.pathMarks α τ.2) σ =
    H σ + Parisi.Spatial.twist (fun _ => s) (Parisi.Spatial.leafField τ α) σ +
      t * F (Parisi.Cascade.pathMarks α τ.2) σ := by
  unfold Parisi.AuxPath.endEnergy
  rw [twist_posAt_aux]

theorem exp_payout_aux {d : Parisi.Dim} {L : Parisi.Side}
    (H : Parisi.AuxPath.Cube d L → ℝ) (s t : ℝ)
    (F : Parisi.AuxPath.Pay d L (Parisi.Spatial.depth d))
    (τ : Parisi.Spatial.Tree d L) (α : Parisi.Spatial.Leaves d) :
    Real.exp (Parisi.AuxPath.payout H s 0 F t (Parisi.Cascade.pathMarks α τ.2)) =
      Parisi.AuxPath.sampPart H s F t τ α := by
  unfold Parisi.AuxPath.payout Parisi.AuxPath.sampPart
  rw [Real.exp_log (partition_pos_aux _)]
  unfold Parisi.partition
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact congrArg Real.exp (energy_eq_aux H s t F τ α σ)

public theorem auxPathSampAlign : Parisi.auxPathSampAlignStatement := by
  unfold Parisi.auxPathSampAlignStatement
  intro d L
  refine ⟨exponent_eq_aux d, ?_⟩
  intro H s F t τ α
  exact exp_payout_aux H s t F τ α

end Parisi.AuxPath.Proofs
