module
public import Parisi.Regression.Statements.Fluctuation

namespace Parisi.Regression.Proofs

open MeasureTheory ProbabilityTheory
open Parisi

private theorem feature_measurable_aux {V : Type} [Fintype V] [DecidableEq V]
    (j : Features V) : Measurable (fun σ : Spin V => feature σ j) :=
  measurable_of_countable _

private theorem regGauge_measurable_aux {V : Type} [Fintype V] [DecidableEq V] (a : ℕ) :
    Measurable (regGauge (V := V) a) := by
  refine Measurable.of_eval fun j => ?_
  have h1 : Measurable (fun x : RegObs V => x.2 a) :=
    (measurable_pi_apply a).comp measurable_snd
  have h2 : Measurable (fun x : RegObs V => feature (x.2 a) j) :=
    (feature_measurable_aux j).comp h1
  have h3 : Measurable (fun x : RegObs V => x.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  exact h2.mul h3

private theorem indicator_one_measurable_aux {V : Type} {S : Set (Noise V)}
    (hS : MeasurableSet S) : Measurable (S.indicator (1 : Noise V → ℝ)) := by
  have h1 : Measurable (fun _ : Noise V => (1 : ℝ)) := measurable_const
  exact h1.indicator hS

private theorem indicator_one_abs_le_aux {V : Type} (S : Set (Noise V)) (x : Noise V) :
    |S.indicator (1 : Noise V → ℝ) x| ≤ 1 := by
  unfold Set.indicator
  split_ifs <;> simp

public theorem RegGaugeImage : Parisi.RegGaugeImageStatement := by
  unfold Parisi.RegGaugeImageStatement
  intro V _ _ A hS hOne hW P hP a
  unfold Parisi.regOne at hOne
  unfold Parisi.regSampling at hS
  obtain ⟨-, -, -, hProb, -, hBoch⟩ := hS
  have := hProb
  constructor
  · exact regGauge_measurable_aux a
  unfold Parisi.regQ
  apply Measure.ext
  intro S hSm
  have hg : Measurable (regGauge (V := V) a) := regGauge_measurable_aux a
  have hind : Measurable (S.indicator (1 : Noise V → ℝ)) := indicator_one_measurable_aux hSm

  have hin : ∀ z : Noise V,
      (∫ τ, S.indicator (1 : Noise V → ℝ) (regGauge a (z, τ))
        ∂(replicas (regG A z)).toMeasure) =
      ∑ σ, Local.spinWeight A z σ * S.indicator (1 : Noise V → ℝ) (Local.gaugeNoise σ z) := by
    intro z
    have h := (hOne (regG A z) a
      (fun σ => S.indicator (1 : Noise V → ℝ) (Local.gaugeNoise σ z))).2
    refine h.trans (Finset.sum_congr rfl fun σ _ => ?_)
    rw [hW z σ]
  have hFm : Measurable (fun y : RegObs V => S.indicator (1 : Noise V → ℝ) (regGauge a y)) :=
    hind.comp hg
  have hFint : Integrable (fun y : RegObs V => S.indicator (1 : Noise V → ℝ) (regGauge a y))
      (regJoint (iid (Features V)).toMeasure (regG A)) :=
    (integrable_const (1 : ℝ)).mono' hFm.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact indicator_one_abs_le_aux S _)
  have key : ((regJoint (iid (Features V)).toMeasure (regG A)).map (regGauge a)).real S
      = P.toMeasure.real S := by
    calc ((regJoint (iid (Features V)).toMeasure (regG A)).map (regGauge a)).real S
        = ∫ y, S.indicator (1 : Noise V → ℝ) y
            ∂((regJoint (iid (Features V)).toMeasure (regG A)).map (regGauge a)) :=
          (integral_indicator_one hSm).symm
      _ = ∫ x, S.indicator (1 : Noise V → ℝ) (regGauge a x)
            ∂(regJoint (iid (Features V)).toMeasure (regG A)) :=
          integral_map hg.aemeasurable hind.aestronglyMeasurable
      _ = ∫ z, ∫ τ, S.indicator (1 : Noise V → ℝ) (regGauge a (z, τ))
            ∂(replicas (regG A z)).toMeasure ∂(iid (Features V)).toMeasure :=
          (hBoch ℝ _ hFm.stronglyMeasurable).2 hFint
      _ = ∫ z, ∑ σ, Local.spinWeight A z σ * S.indicator (1 : Noise V → ℝ) (Local.gaugeNoise σ z)
            ∂(iid (Features V)).toMeasure :=
          integral_congr_ae (ae_of_all _ hin)
      _ = ∫ z, S.indicator (1 : Noise V → ℝ) z ∂P.toMeasure :=
          hP (S.indicator (1 : Noise V → ℝ)) (indicator_one_measurable_aux hSm)
            (fun z => indicator_one_abs_le_aux S z)
      _ = P.toMeasure.real S := integral_indicator_one hSm
  rw [measureReal_def, measureReal_def] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key

end Parisi.Regression.Proofs
