module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma sign_mul_self' (b : Bool) : Parisi.sign b * Parisi.sign b = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma edgeSign_mul_self {V : Type} (σ : Parisi.Spin V) (e : Parisi.Edge V) :
    Parisi.edgeSign σ e * Parisi.edgeSign σ e = 1 := by
  obtain ⟨s, hs⟩ := e
  revert hs
  refine Sym2.inductionOn s (fun a b => ?_)
  intro hs
  have ha := sign_mul_self' (σ a)
  have hb := sign_mul_self' (σ b)
  simp only [Parisi.edgeSign, Sym2.lift_mk]
  linear_combination (Parisi.sign (σ b) * Parisi.sign (σ b)) * ha + hb

private lemma feature_mul_self {V : Type} (σ : Parisi.Spin V) (j : Parisi.Features V) :
    Parisi.feature σ j * Parisi.feature σ j = 1 := by
  rcases j with i | e
  · exact sign_mul_self' (σ i)
  · exact edgeSign_mul_self σ e

private lemma gauge_inl {d : Parisi.Dim} {L : Parisi.Side} (σ : Parisi.Spin (Parisi.Torus d L))
    (z : Parisi.Spatial.Inputs d L → ℝ) (j : Parisi.Features (Parisi.Torus d L)) :
    Parisi.auxPathProjGauge σ z (Sum.inl j) = Parisi.feature σ j * z (Sum.inl j) := rfl

private lemma gauge_inr {d : Parisi.Dim} {L : Parisi.Side} (σ : Parisi.Spin (Parisi.Torus d L))
    (z : Parisi.Spatial.Inputs d L → ℝ) (ix : Fin (Parisi.Spatial.depth d) × Parisi.Torus d L) :
    Parisi.auxPathProjGauge σ z (Sum.inr ix) = Parisi.sign (σ ix.2) * z (Sum.inr ix) := rfl

private lemma gauge_involutive {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Function.Involutive (Parisi.auxPathProjGauge σ) := by
  intro z
  funext i
  rcases i with j | ix
  · show Parisi.feature σ j * (Parisi.feature σ j * z (Sum.inl j)) = z (Sum.inl j)
    rw [← mul_assoc, feature_mul_self, one_mul]
  · show Parisi.sign (σ ix.2) * (Parisi.sign (σ ix.2) * z (Sum.inr ix)) = z (Sum.inr ix)
    rw [← mul_assoc, sign_mul_self', one_mul]

private lemma gauge_measurable {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Measurable (Parisi.auxPathProjGauge σ) := by
  refine measurable_pi_iff.mpr fun i => ?_
  rcases i with j | ix
  · show Measurable fun z : Parisi.Spatial.Inputs d L → ℝ => Parisi.feature σ j * z (Sum.inl j)
    exact measurable_const.mul (measurable_pi_apply (Sum.inl j))
  · show Measurable fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Parisi.sign (σ ix.2) * z (Sum.inr ix)
    exact measurable_const.mul (measurable_pi_apply (Sum.inr ix))

private lemma gauge_embedding {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    MeasurableEmbedding (Parisi.auxPathProjGauge σ) :=
  (MeasurableEquiv.ofInvolutive _ (gauge_involutive σ) (gauge_measurable σ)).measurableEmbedding

private lemma iid_eq_pi (I : Type) [Fintype I] :
    (Parisi.iid I).toMeasure = Measure.pi fun _ : I => ProbabilityTheory.gaussianReal 0 1 := by
  rw [show (Parisi.iid I).toMeasure =
      Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1 from rfl]
  exact Measure.infinitePi_eq_pi _

private lemma gauge_mp_noise {d : Parisi.Dim} {L : Parisi.Side}
    (hG : Parisi.Contracts.GaugeStatement) (σ : Parisi.Spin (Parisi.Torus d L)) :
    MeasurePreserving (Parisi.Local.gaugeNoise σ)
      (Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure
      (Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure := by
  unfold Parisi.Contracts.GaugeStatement at hG
  refine ⟨?_, ?_⟩
  · refine measurable_pi_iff.mpr fun j => ?_
    exact measurable_const.mul (measurable_pi_apply j)
  · have h := congrArg ProbabilityMeasure.toMeasure
      ((hG (Parisi.Torus d L) (fun _ => 0)).1 σ)
    simpa using h

private lemma gauge_eq_comp {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.auxPathProjGauge σ =
      ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Parisi.Spatial.Inputs d L => ℝ)).symm ∘
        Prod.map (Parisi.Local.gaugeNoise σ)
          (fun (w : Fin (Parisi.Spatial.depth d) × Parisi.Torus d L → ℝ)
            (i : Fin (Parisi.Spatial.depth d) × Parisi.Torus d L) => Parisi.sign (σ i.2) * w i) ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Parisi.Spatial.Inputs d L => ℝ)) := by
  funext z i
  rcases i with j | ix
  · rfl
  · rfl

private lemma gauge_mp {d : Parisi.Dim} {L : Parisi.Side}
    (hG : Parisi.Contracts.GaugeStatement) (σ : Parisi.Spin (Parisi.Torus d L))
    (hP : MeasurePreserving
      (fun (z : Fin (Parisi.Spatial.depth d) × Parisi.Torus d L → ℝ)
        (i : Fin (Parisi.Spatial.depth d) × Parisi.Torus d L) => Parisi.sign (σ i.2) * z i)
      (Parisi.iid (Fin (Parisi.Spatial.depth d) × Parisi.Torus d L)).toMeasure
      (Parisi.iid (Fin (Parisi.Spatial.depth d) × Parisi.Torus d L)).toMeasure) :
    MeasurePreserving (Parisi.auxPathProjGauge σ)
      (Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure
      (Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure := by
  have hF := gauge_mp_noise hG σ
  rw [iid_eq_pi (Parisi.Features (Parisi.Torus d L))] at hF
  rw [iid_eq_pi (Fin (Parisi.Spatial.depth d) × Parisi.Torus d L)] at hP
  rw [iid_eq_pi (Parisi.Spatial.Inputs d L), gauge_eq_comp σ]
  exact (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Parisi.Spatial.Inputs d L => ProbabilityTheory.gaussianReal 0 1)).comp
    ((hF.prod hP).comp
      (measurePreserving_sumPiEquivProdPi
        (fun _ : Parisi.Spatial.Inputs d L => ProbabilityTheory.gaussianReal 0 1)))

public theorem auxPathProjGaugeLaw : Parisi.auxPathProjGaugeLawStatement := by
  unfold Parisi.auxPathProjGaugeLawStatement
  intro hG d L σ hP
  unfold Parisi.auxPathProjPreserves at hP ⊢
  exact ⟨gauge_embedding σ, gauge_mp hG σ hP.2⟩

end Parisi.AuxPath.Proofs
