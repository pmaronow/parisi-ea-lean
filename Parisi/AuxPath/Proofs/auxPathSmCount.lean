module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial MeasureTheory Set

private lemma twist_sum_comb {d : Dim} {L : Side} (σ : Spin (Torus d L)) (a b : ℝ)
    (f g : Vec d L) :
    ∑ x, (a * f x + b * g x) * sign (σ x) =
      a * ∑ x, f x * sign (σ x) + b * ∑ x, g x * sign (σ x) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma spin_exponent_convexOn {d : Dim} {L : Side} (σ : Spin (Torus d L)) :
    ConvexOn ℝ univ (fun w : AuxPathSmSpace d L =>
      w.1 σ + twist (fun _ => 1) w.2 σ) := by
  refine ⟨convex_univ, fun w _ v _ a b _ _ _ => ?_⟩
  simp only [smul_eq_mul, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    Pi.add_apply, Pi.smul_apply, twist, one_mul]
  rw [twist_sum_comb σ a b w.2 v.2]
  apply le_of_eq
  ring

private instance spin_nonempty (d : Dim) (L : Side) : Nonempty (Spin (Torus d L)) :=
  ⟨fun _ => true⟩

private lemma log_partition_eq_count {d : Dim} {L : Side} (w : AuxPathSmSpace d L) :
    Real.log (∫ σ, Real.exp (1 * (w.1 σ + twist (fun _ => 1) w.2 σ))
      ∂(Measure.count : Measure (Spin (Torus d L)))) / 1 =
      Real.log (auxPathSmPartition w) := by
  rw [integral_count, div_one]
  simp only [auxPathSmPartition, partition, one_mul]

public theorem auxPathSmCount : Parisi.auxPathSmCountStatement := by
  unfold Parisi.auxPathSmCountStatement
  intro hconv d L
  have key := hconv (E := AuxPathSmSpace d L) (A := Spin (Torus d L))
    (μ := (Measure.count : Measure (Spin (Torus d L))))
    (F := fun σ w => w.1 σ + twist (fun _ => 1) w.2 σ) (m := 1) one_pos
    (fun σ => spin_exponent_convexOn σ)
    (fun _ => Integrable.of_finite)
  have hfun : (fun w : AuxPathSmSpace d L =>
      Real.log (∫ σ, Real.exp (1 * (w.1 σ + twist (fun _ => 1) w.2 σ))
        ∂(Measure.count : Measure (Spin (Torus d L)))) / 1) =
      fun w => Real.log (auxPathSmPartition w) :=
    funext fun w => log_partition_eq_count w
  have key' : ConvexOn ℝ univ (fun w : AuxPathSmSpace d L => Real.log (auxPathSmPartition w)) := by
    rw [← hfun]
    exact key
  exact key'

end Parisi.AuxPath.Proofs
