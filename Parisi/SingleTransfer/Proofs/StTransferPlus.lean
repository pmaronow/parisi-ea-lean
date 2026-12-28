module
public import Parisi.SingleTransfer.Statements.Variance

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.Spatial Parisi.ST Parisi.Local MeasureTheory

variable {d : Parisi.Dim} {L : Parisi.Side}

private theorem spinProduct_self_eq (σ : Parisi.Spin (Parisi.Torus d L)) :
    spinProduct σ σ = allPlus (Parisi.Torus d L) := by
  funext i
  simp [spinProduct, allPlus]

private theorem pathLog_continuous (p : Parisi.Parameters) (s : ℝ)
    (σ : Parisi.Spin (Parisi.Torus d L)) (hc : Continuous (potential p s σ)) :
    Continuous (fun z : Parisi.Spatial.Inputs d L → ℝ => pathLog p s z σ) := by
  have heq : (fun z : Parisi.Spatial.Inputs d L → ℝ => pathLog p s z σ) =
      fun z => (∑ i, z i ^ 2) / 2 - potential p s σ z := by
    funext z
    unfold potential
    ring
  rw [heq]
  exact (Continuous.div_const
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) 2).sub hc

private theorem plus_gauge_eq (p : Parisi.Parameters) (s : ℝ) (G : Parisi.ST.Joint d L)
    (hG : GaugeJoint G) (σ : Parisi.Spin (Parisi.Torus d L))
    (hP : PathSym p s (gaugeNoise σ) (signedVec σ) (spinProduct σ)) :
    (fun z => Real.exp (pathLog p s z (allPlus (Parisi.Torus d L))) *
        G z (allPlus (Parisi.Torus d L))) ∘ jointMap (gaugeNoise σ) (signedVec σ) =
      fun z => Real.exp (pathLog p s z σ) * G z σ := by
  obtain ⟨_, _, hlog⟩ := hP
  funext z
  have hG' := hG σ z σ
  have hl := hlog z σ
  rw [spinProduct_self_eq] at hG' hl
  simp only [Function.comp_apply]
  rw [hl, hG']

private theorem slice_facts (p : Parisi.Parameters) (s : ℝ) (G : Parisi.ST.Joint d L)
    (hG : GaugeJoint G) (σ : Parisi.Spin (Parisi.Torus d L))
    (hP : PathSym p s (gaugeNoise σ) (signedVec σ) (spinProduct σ))
    (hh : Integrable (fun z => Real.exp (pathLog p s z (allPlus (Parisi.Torus d L))) *
        G z (allPlus (Parisi.Torus d L))) (iid (Parisi.Spatial.Inputs d L)).toMeasure) :
    Integrable (fun z => Real.exp (pathLog p s z σ) * G z σ)
        (iid (Parisi.Spatial.Inputs d L)).toMeasure ∧
      ∫ z, Real.exp (pathLog p s z σ) * G z σ ∂(iid (Parisi.Spatial.Inputs d L)).toMeasure =
        ∫ z, Real.exp (pathLog p s z (allPlus (Parisi.Torus d L))) *
          G z (allPlus (Parisi.Torus d L)) ∂(iid (Parisi.Spatial.Inputs d L)).toMeasure := by
  have hcomp := plus_gauge_eq p s G hG σ hP
  obtain ⟨⟨hmp, hemb⟩, _, _⟩ := hP
  rw [← hcomp]
  exact ⟨(hmp.integrable_comp_emb hemb).2 hh,
    hmp.integral_comp hemb (fun z => Real.exp (pathLog p s z (allPlus (Parisi.Torus d L))) *
      G z (allPlus (Parisi.Torus d L)))⟩

public theorem StTransferPlus : Parisi.StTransferPlusStatement := by
  intro p d L hpf s hs hGP P hP
  unfold Transfers
  intro G hG hint
  have hpot : ∀ σ : Parisi.Spin (Parisi.Torus d L), Continuous (potential p s σ) :=
    fun σ => ((hpf.1 s hs).2 σ).1.continuous
  have hlogc : Continuous (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      pathLog p s z (allPlus (Parisi.Torus d L))) :=
    pathLog_continuous p s _ (hpot _)
  have hcardne : (Fintype.card (Parisi.ST.X d L) : ℝ) ≠ 0 := by
    have : Nonempty (Parisi.ST.X d L) := ⟨allPlus (Parisi.Torus d L)⟩
    have hpos : 0 < Fintype.card (Parisi.ST.X d L) := Fintype.card_pos
    exact_mod_cast hpos.ne'
  have hPμ : P.toMeasure = (iid (Parisi.Spatial.Inputs d L)).toMeasure.withDensity
      (fun z => ENNReal.ofReal (plusMass p d L s z)) := hP
  have hnn : ∀ z : Parisi.Spatial.Inputs d L → ℝ, 0 ≤ plusMass p d L s z := by
    intro z
    unfold plusMass
    exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hmassC : Continuous (fun z : Parisi.Spatial.Inputs d L → ℝ => plusMass p d L s z) := by
    unfold plusMass
    exact continuous_const.mul (Real.continuous_exp.comp hlogc)
  have hmeasD : Measurable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      ENNReal.ofReal (plusMass p d L s z)) :=
    ENNReal.measurable_ofReal.comp hmassC.measurable
  have hfin : ∀ᵐ z ∂(iid (Parisi.Spatial.Inputs d L)).toMeasure,
      ENNReal.ofReal (plusMass p d L s z) < ⊤ :=
    ae_of_all _ fun z => ENNReal.ofReal_lt_top
  have key : ∀ z : Parisi.Spatial.Inputs d L → ℝ,
      (ENNReal.ofReal (plusMass p d L s z)).toReal • plusEval G z =
        (Fintype.card (Parisi.ST.X d L) : ℝ) *
          (Real.exp (pathLog p s z (allPlus (Parisi.Torus d L))) *
            G z (allPlus (Parisi.Torus d L))) := by
    intro z
    rw [ENNReal.toReal_ofReal (hnn z), smul_eq_mul]
    unfold plusMass plusEval
    ring

  have hint' : Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      (Fintype.card (Parisi.ST.X d L) : ℝ) *
        (Real.exp (pathLog p s z (allPlus (Parisi.Torus d L))) *
          G z (allPlus (Parisi.Torus d L))))
      (iid (Parisi.Spatial.Inputs d L)).toMeasure := by
    rw [hPμ, integrable_withDensity_iff_integrable_smul' hmeasD hfin] at hint
    exact hint.congr (ae_of_all _ key)
  have hh : Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Real.exp (pathLog p s z (allPlus (Parisi.Torus d L))) *
        G z (allPlus (Parisi.Torus d L)))
      (iid (Parisi.Spatial.Inputs d L)).toMeasure := by
    have h2 := hint'.const_mul (Fintype.card (Parisi.ST.X d L) : ℝ)⁻¹
    refine h2.congr (ae_of_all _ fun z => ?_)
    exact inv_mul_cancel_left₀ hcardne _
  have hfacts : ∀ σ : Parisi.Spin (Parisi.Torus d L),
      Integrable (fun z => Real.exp (pathLog p s z σ) * G z σ)
          (iid (Parisi.Spatial.Inputs d L)).toMeasure ∧
        ∫ z, Real.exp (pathLog p s z σ) * G z σ ∂(iid (Parisi.Spatial.Inputs d L)).toMeasure =
          ∫ z, Real.exp (pathLog p s z (allPlus (Parisi.Torus d L))) *
            G z (allPlus (Parisi.Torus d L)) ∂(iid (Parisi.Spatial.Inputs d L)).toMeasure :=
    fun σ => slice_facts p s G hG σ (hGP σ) hh

  have hR : ∫ z, plusEval G z ∂((iid (Parisi.Spatial.Inputs d L)).toMeasure.withDensity
      (fun z => ENNReal.ofReal (plusMass p d L s z))) =
      (Fintype.card (Parisi.ST.X d L) : ℝ) *
        ∫ z, Real.exp (pathLog p s z (allPlus (Parisi.Torus d L))) *
          G z (allPlus (Parisi.Torus d L)) ∂(iid (Parisi.Spatial.Inputs d L)).toMeasure := by
    rw [integral_withDensity_eq_integral_toReal_smul hmeasD hfin]
    rw [integral_congr_ae (ae_of_all _ key), integral_const_mul]
  refine ⟨?_, ?_⟩
  · intro σ
    exact (hfacts σ).1
  · unfold pathMean
    rw [integral_finsetSum Finset.univ (fun σ _ => (hfacts σ).1)]
    rw [hPμ, hR]
    rw [Finset.sum_congr rfl (fun σ _ => (hfacts σ).2), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]

end Parisi.SingleTransfer.Proofs
