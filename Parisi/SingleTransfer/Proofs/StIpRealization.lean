module
public import Parisi.SingleTransfer.Statements.Interpolation

set_option maxHeartbeats 400000

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma twist_const_smul {d : Dim} {L : Side} (s : ℝ) (y : Parisi.Spatial.Vec d L)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.Spatial.twist (fun _ => s) y σ = s * Parisi.Spatial.twist (fun _ => 1) y σ := by
  unfold Parisi.Spatial.twist
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma tilt_eq_leafExponent {d : Dim} {L : Side} (p : Parameters) (s : ℝ)
    (e : Parisi.Spatial.Env d L) (α : Parisi.Spatial.Leaves d)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.ST.Ip.baseEnergy p e (α, σ) + s * Parisi.ST.Ip.leafScore e (α, σ) =
      Parisi.Spatial.leafExponent p s e α σ := by
  simp only [Parisi.ST.Ip.baseEnergy, Parisi.ST.Ip.leafScore, Parisi.ST.Ip.terminal,
    Parisi.ST.Ip.readData, Parisi.Spatial.leafExponent, Parisi.Spatial.leafField,
    Function.comp_apply]
  rw [twist_const_smul s]

private lemma thermal_eq_ratio {d : Dim} {L : Side} (p : Parameters) (s : ℝ)
    (F : Parisi.ST.Ip.Data d L → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (e : Parisi.Spatial.Env d L) (he : Parisi.ST.Ip.regularAt p s e) :
    Parisi.ST.Ip.thermal p F s e =
      (∫ α, ∑ σ, Real.exp (Parisi.Spatial.leafExponent p s e α σ) *
          F (e.1, Parisi.Cascade.pathMarks α e.2.2, σ) ∂e.2.1.toMeasure) /
        (∫ α, Parisi.partition (Parisi.Spatial.leafExponent p s e α) ∂e.2.1.toMeasure) := by
  have hexp : Integrable (fun q : Parisi.ST.Ip.Label d L =>
      Real.exp (Parisi.ST.Ip.baseEnergy p e q + s * Parisi.ST.Ip.leafScore e q))
      (e.2.1.toMeasure.prod Measure.count) := he.1
  have hmeas : Measurable (fun q : Parisi.ST.Ip.Label d L =>
      F (Parisi.ST.Ip.readData e q)) :=
    measurable_of_countable _
  have hnum : Integrable (fun q : Parisi.ST.Ip.Label d L =>
      Real.exp (Parisi.ST.Ip.baseEnergy p e q + s * Parisi.ST.Ip.leafScore e q) *
        F (Parisi.ST.Ip.readData e q)) (e.2.1.toMeasure.prod Measure.count) :=
    hexp.mul_bdd (c := C) hmeas.aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hC _)
  unfold Parisi.ST.Ip.thermal Parisi.ST.Ip.stGibbs Parisi.ST.Ip.base
  rw [integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]
  congr 1
  · rw [integral_prod _ hnum]
    refine integral_congr_ae (ae_of_all _ fun α => ?_)
    dsimp only
    rw [integral_count]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [tilt_eq_leafExponent]
    rfl
  · rw [integral_prod _ hexp]
    refine integral_congr_ae (ae_of_all _ fun α => ?_)
    dsimp only
    rw [integral_count]
    unfold Parisi.partition
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [tilt_eq_leafExponent]

public theorem StIpRealization : Parisi.StIpRealizationStatement := by
  intro p d L s hreg F _hF hb _hint
  unfold Parisi.ST.Ip.bounded at hb
  obtain ⟨C, hC⟩ := hb
  unfold Parisi.Spatial.leafMean
  refine integral_congr_ae ?_
  filter_upwards [hreg] with e he
  exact thermal_eq_ratio p s F C hC e he

end Parisi.SingleTransfer.Proofs
