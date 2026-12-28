-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace StatLean.Minimaxity

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ}

private lemma klDiv_map_measurableEquiv (e : α ≃ᵐ γ) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have hf := e.measurableEmbedding
  have : IsFiniteMeasure (μ.map e) := μ.isFiniteMeasure_map e
  have : IsFiniteMeasure (ν.map e) := ν.isFiniteMeasure_map e
  by_cases hμν : μ ≪ ν
  · have hμν' : μ.map e ≪ ν.map e := hf.absolutelyContinuous_map hμν
    rw [klDiv_eq_lintegral_klFun_of_ac hμν', klDiv_eq_lintegral_klFun_of_ac hμν,
      hf.lintegral_map]
    refine lintegral_congr_ae ?_
    filter_upwards [hf.rnDeriv_map μ ν] with x hx
    rw [hx]
  · have hne : ¬ (μ.map e ≪ ν.map e) := by
      intro hac
      apply hμν
      have h := hac.map e.symm.measurable
      rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
    rw [klDiv_of_not_ac hμν, klDiv_of_not_ac hne]

private lemma klDiv_prod_const_fst (μ₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    klDiv (μ₁.prod μ₂) (μ₁.prod ν₂) = klDiv μ₂ ν₂ := by
  rw [← klDiv_map_measurableEquiv (MeasurableEquiv.prodComm : α × β ≃ᵐ β × α)
    (μ₁.prod μ₂) (μ₁.prod ν₂),
    show ⇑(MeasurableEquiv.prodComm : α × β ≃ᵐ β × α) = Prod.swap from rfl,
    Measure.prod_swap, Measure.prod_swap, ← Measure.compProd_const, ← Measure.compProd_const,
    klDiv_compProd_left]

theorem klDiv_prod_eq_add
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
  rw [← Measure.compProd_const (μ := μ₁) (ν := μ₂),
    ← Measure.compProd_const (μ := ν₁) (ν := ν₂), klDiv_compProd_eq_add,
    Measure.compProd_const, Measure.compProd_const, klDiv_prod_const_fst]

theorem klDiv_pi_eq_nsmul (n : ℕ) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν)
      = n • klDiv μ ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty, klDiv_self, zero_nsmul]
  | succ n ih =>
    have hμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).map_eq
    have hν := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).map_eq
    rw [← klDiv_map_measurableEquiv (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0)
      (Measure.pi fun _ : Fin (n + 1) => μ) (Measure.pi fun _ : Fin (n + 1) => ν),
      hμ, hν, klDiv_prod_eq_add, ih, succ_nsmul, add_comm]

open Real in

private lemma klFun_compensation_le {M : ℕ} (_hM : 0 < M) {W : ℝ} (hW : 0 ≤ W)
    {Q R : Fin M → ℝ} (_hQ : ∀ k, 0 ≤ Q k) (hR : ∀ k, 0 ≤ R k)
    (hQR : ∀ k, Q k = R k * W) (hsum : ∑ k, Q k = (M : ℝ) * W) :
    ∑ k, W * klFun (R k) ≤ ∑ k, klFun (Q k) := by
  have hterm : ∀ k, klFun (Q k) - W * klFun (R k) = Q k * Real.log W + 1 - W := by
    intro k
    rw [klFun_apply, klFun_apply]
    rcases eq_or_lt_of_le (hR k) with h0 | hRpos
    · have hQk : Q k = 0 := by rw [hQR k, ← h0, zero_mul]
      rw [hQk, ← h0]; simp
    · rcases eq_or_lt_of_le hW with hw0 | hWpos
      · have hQk : Q k = 0 := by rw [hQR k, ← hw0, mul_zero]
        rw [hQk, ← hw0]; simp
      · have hlog : Real.log (Q k) = Real.log (R k) + Real.log W := by
          rw [hQR k, Real.log_mul hRpos.ne' hWpos.ne']
        linear_combination (Real.log (R k) - 1) * (hQR k) + Q k * hlog
  have key : ∑ k, (klFun (Q k) - W * klFun (R k)) = (M : ℝ) * klFun W := by
    rw [Finset.sum_congr rfl (fun k _ => hterm k), klFun_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hnn : 0 ≤ (M : ℝ) * klFun W :=
    mul_nonneg (Nat.cast_nonneg M) (klFun_nonneg hW)
  rw [Finset.sum_sub_distrib] at key
  linarith

private lemma rnDeriv_finsetSum_ae {ι : Type*} (s : Finset ι) (P : ι → Measure α)
    (ξ : Measure α) [SigmaFinite ξ] [∀ i, IsFiniteMeasure (P i)] :
    (∑ i ∈ s, P i).rnDeriv ξ =ᵐ[ξ] ∑ i ∈ s, (P i).rnDeriv ξ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Measure.rnDeriv_add' (P i) (∑ k ∈ s, P k) ξ, ih] with x h1 h2
      rw [Finset.sum_insert hi, Pi.add_apply, h1, Pi.add_apply, h2]

private lemma klDiv_mixture_minimizes {M : ℕ} (P : Fin M → Measure α) (Q : Measure α)
    [∀ j, IsProbabilityMeasure (P j)] [IsProbabilityMeasure Q] :
    ∑ j, klDiv (P j) ((M : ℝ≥0∞)⁻¹ • ∑ k, P k) ≤ ∑ j, klDiv (P j) Q := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  have : NeZero M := ⟨hM0⟩
  by_cases hAC : ∀ j, P j ≪ Q
  ·

    have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hMne : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne M)
    have hMinv_ne : (M : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top M)
    have hfin : IsFiniteMeasure ((M : ℝ≥0∞)⁻¹ • ∑ k, P k) := by
      constructor
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hMne).lt_top (measure_lt_top _ _)

    have hSQ : (∑ k, P k) ≪ Q := by
      refine Finset.sum_induction _ (· ≪ Q) (fun _ _ => Measure.AbsolutelyContinuous.add_left)
        (Measure.AbsolutelyContinuous.zero Q) (fun k _ => hAC k)
    have hQbarQ : ((M : ℝ≥0∞)⁻¹ • ∑ k, P k) ≪ Q :=
      (Measure.smul_absolutelyContinuous).trans hSQ
    have hPjQbar : ∀ j, P j ≪ (M : ℝ≥0∞)⁻¹ • ∑ k, P k := fun j =>
      (Measure.absolutelyContinuous_of_le
        (Finset.single_le_sum (f := fun k => P k) (fun i _ => Measure.zero_le _)
          (Finset.mem_univ j))).smul_right hMinv_ne

    have hsum_ae : (fun x => ∑ k, (P k).rnDeriv Q x)
        =ᵐ[Q] (fun x => (M : ℝ≥0∞) * ((M : ℝ≥0∞)⁻¹ • ∑ k, P k).rnDeriv Q x) := by
      have hS : (M : ℝ≥0∞) • ((M : ℝ≥0∞)⁻¹ • ∑ k, P k) = ∑ k, P k := by
        rw [smul_smul, ENNReal.mul_inv_cancel hMne (ENNReal.natCast_ne_top M), one_smul]
      have h1 := rnDeriv_finsetSum_ae Finset.univ (fun k => P k) Q
      have h2 : (∑ k, P k).rnDeriv Q
          =ᵐ[Q] (fun x => (M : ℝ≥0∞) * ((M : ℝ≥0∞)⁻¹ • ∑ k, P k).rnDeriv Q x) := by
        nth_rewrite 1 [← hS]
        filter_upwards [Measure.rnDeriv_smul_left_of_ne_top
          ((M : ℝ≥0∞)⁻¹ • ∑ k, P k) Q (ENNReal.natCast_ne_top M)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
      filter_upwards [h1, h2] with x e1 e2
      rw [← Finset.sum_apply, ← e1, e2]

    have hchain_ae : ∀ᵐ x ∂Q, ∀ j,
        (P j).rnDeriv ((M : ℝ≥0∞)⁻¹ • ∑ k, P k) x * ((M : ℝ≥0∞)⁻¹ • ∑ k, P k).rnDeriv Q x
          = (P j).rnDeriv Q x := by
      rw [ae_all_iff]
      intro j
      filter_upwards [Measure.rnDeriv_mul_rnDeriv (hPjQbar j)] with x hx
      rwa [Pi.mul_apply] at hx
    have hPktop : ∀ᵐ x ∂Q, ∀ k, (P k).rnDeriv Q x ≠ ∞ := by
      rw [ae_all_iff]; intro k; exact Measure.rnDeriv_ne_top (P k) Q

    have hLHS : ∀ j, klDiv (P j) ((M : ℝ≥0∞)⁻¹ • ∑ k, P k)
        = ∫⁻ x, ((M : ℝ≥0∞)⁻¹ • ∑ k, P k).rnDeriv Q x
            * ENNReal.ofReal (klFun ((P j).rnDeriv ((M : ℝ≥0∞)⁻¹ • ∑ k, P k) x).toReal) ∂Q := by
      intro j
      rw [klDiv_eq_lintegral_klFun_of_ac (hPjQbar j),
        ← lintegral_rnDeriv_mul hQbarQ (by fun_prop)]
    have hRHS : ∀ j, klDiv (P j) Q
        = ∫⁻ x, ENNReal.ofReal (klFun ((P j).rnDeriv Q x).toReal) ∂Q :=
      fun j => klDiv_eq_lintegral_klFun_of_ac (hAC j)
    rw [Finset.sum_congr rfl (fun j _ => hLHS j),
      Finset.sum_congr rfl (fun j _ => hRHS j),
      ← lintegral_finsetSum _ (fun j _ => by fun_prop),
      ← lintegral_finsetSum _ (fun j _ => by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [hsum_ae, hchain_ae, hPktop,
      Measure.rnDeriv_ne_top ((M : ℝ≥0∞)⁻¹ • ∑ k, P k) Q] with x hsum hchain hktop hWtop

    set W := (((M : ℝ≥0∞)⁻¹ • ∑ k, P k).rnDeriv Q x).toReal with hW_def
    set Qr := fun k => ((P k).rnDeriv Q x).toReal with hQr_def
    set Rr := fun k => ((P k).rnDeriv ((M : ℝ≥0∞)⁻¹ • ∑ k, P k) x).toReal with hRr_def
    have hQR : ∀ k, Qr k = Rr k * W := fun k => by
      simp only [hQr_def, hRr_def, hW_def, ← ENNReal.toReal_mul, hchain k]
    have hsumB : ∑ k, Qr k = (M : ℝ) * W := by
      simp only [hQr_def, hW_def]
      rw [← ENNReal.toReal_sum (fun k _ => hktop k), hsum, ENNReal.toReal_mul,
        ENNReal.toReal_natCast]
    have hbase := klFun_compensation_le hMpos (W := W) ENNReal.toReal_nonneg
      (Q := Qr) (R := Rr) (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
      hQR hsumB
    have hRnonneg : ∀ k, 0 ≤ W * klFun (Rr k) := fun k =>
      mul_nonneg ENNReal.toReal_nonneg (klFun_nonneg ENNReal.toReal_nonneg)
    calc ∑ k, ((M : ℝ≥0∞)⁻¹ • ∑ k, P k).rnDeriv Q x
            * ENNReal.ofReal (klFun (Rr k))
        = ENNReal.ofReal (∑ k, W * klFun (Rr k)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hRnonneg k)]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [hW_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hWtop]
      _ ≤ ENNReal.ofReal (∑ k, klFun (Qr k)) := ENNReal.ofReal_le_ofReal hbase
      _ = ∑ k, ENNReal.ofReal (klFun (Qr k)) :=
          ENNReal.ofReal_sum_of_nonneg
            (fun k _ => klFun_nonneg ENNReal.toReal_nonneg)
  · rw [not_forall] at hAC
    obtain ⟨j₀, hj₀⟩ := hAC
    have htop : klDiv (P j₀) Q = ⊤ := klDiv_of_not_ac hj₀
    have hle : klDiv (P j₀) Q ≤ ∑ j, klDiv (P j) Q :=
      Finset.single_le_sum (f := fun j => klDiv (P j) Q) (fun i _ => zero_le)
        (Finset.mem_univ j₀)
    have hsum : ∑ j, klDiv (P j) Q = ⊤ := top_le_iff.mp (htop ▸ hle)
    rw [hsum]
    exact le_top

theorem sum_klDiv_mixture_le {M : ℕ} (P : Fin M → Measure α) (Q : Measure α)
    [∀ j, IsProbabilityMeasure (P j)] [IsProbabilityMeasure Q] :
    ∑ j, klDiv (P j) ((M : ℝ≥0∞)⁻¹ • ∑ k, P k) ≤ ∑ j, klDiv (P j) Q :=
  klDiv_mixture_minimizes P Q

end StatLean.Minimaxity
