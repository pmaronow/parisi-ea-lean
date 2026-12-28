module
public import Parisi.Gauge.Statements.Measures

namespace Parisi.Gauge.Proofs

open MeasureTheory
open scoped ENNReal
open Parisi.Local

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem weight_measurable (a : Noise V) (hreg : gaugeRegular a) (σ : Spin V) :
    Measurable (fun z : Noise V => ENNReal.ofReal (spinWeight a z σ)) :=
  (hreg.2.1 σ).measurable.ennreal_ofReal

private theorem weight_nonneg (a : Noise V) (hreg : gaugeRegular a) (z : Noise V) (σ : Spin V) :
    0 ≤ spinWeight a z σ :=
  (hreg.2.2.1 z σ).1.le

private theorem marginal_eq (a : Noise V) :
    marginalGauge a = ENNReal.ofReal (2 ^ Fintype.card V) • gaugeRaw a none := by
  have hM : (0 : ℝ) ≤ 2 ^ Fintype.card V := by positivity
  have hfun : (fun z : Noise V => ENNReal.ofReal (2 ^ Fintype.card V * spinWeight a z (allPlus V)))
      = ENNReal.ofReal (2 ^ Fintype.card V) •
        (fun z : Noise V => ENNReal.ofReal (spinWeight a z (allPlus V))) := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul]
    exact ENNReal.ofReal_mul hM
  have hraw : gaugeRaw a none =
      (iid (Features V)).toMeasure.withDensity
        (fun z : Noise V => ENNReal.ofReal (spinWeight a z (allPlus V))) := rfl
  rw [hraw, marginalGauge, hfun, withDensity_smul' _ _ ENNReal.ofReal_ne_top]

private theorem raw_joint_eq (a : Noise V) (hreg : gaugeRegular a) (τ : Spin V) :
    gaugeRaw a (some τ) =
      (gaugeRaw a none).withDensity (fun z : Noise V => ENNReal.ofReal (spinWeight a z τ)) := by
  have hmul : (fun z : Noise V => ENNReal.ofReal (gaugeLikelihood a (some τ) z)) =
      (fun z : Noise V => ENNReal.ofReal (spinWeight a z (allPlus V))) *
        (fun z : Noise V => ENNReal.ofReal (spinWeight a z τ)) := by
    funext z
    show ENNReal.ofReal (spinWeight a z (allPlus V) * spinWeight a z τ) =
      ENNReal.ofReal (spinWeight a z (allPlus V)) * ENNReal.ofReal (spinWeight a z τ)
    exact ENNReal.ofReal_mul (weight_nonneg a hreg z (allPlus V))
  have hraw : gaugeRaw a none =
      (iid (Features V)).toMeasure.withDensity
        (fun z : Noise V => ENNReal.ofReal (spinWeight a z (allPlus V))) := rfl
  have hjoint : gaugeRaw a (some τ) =
      (iid (Features V)).toMeasure.withDensity
        (fun z : Noise V => ENNReal.ofReal (gaugeLikelihood a (some τ) z)) := rfl
  rw [hraw, hjoint, hmul,
    withDensity_mul _ (weight_measurable a hreg (allPlus V)) (weight_measurable a hreg τ)]

private theorem joint_eq (a : Noise V) (hreg : gaugeRegular a) (τ : Spin V) :
    jointGauge a τ = ENNReal.ofReal (2 ^ Fintype.card V) • gaugeRaw a (some τ) := by
  rw [jointGauge, marginal_eq a, withDensity_smul_measure, raw_joint_eq a hreg τ]

public theorem GaugeCount : Parisi.GaugeCountStatement := by
  intro V _ _ a hreg t
  cases t with
  | none => exact marginal_eq a
  | some τ => exact joint_eq a hreg τ

end Parisi.Gauge.Proofs
