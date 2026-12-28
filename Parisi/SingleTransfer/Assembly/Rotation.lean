module
public import Parisi.SingleTransfer.Statements.Rotation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

public section
noncomputable section
open MeasureTheory Set Filter
namespace Parisi
open Spatial Local Contracts Parisi.ST

theorem StRotationLaw_of_leaves (pack : StRoPackStatement) (orth : StRoOrthStatement)
    (gram : StRoGramStatement) (act : StRoActionStatement) : StRotationLawStatement := by
  intro hg d L Z u
  change MeasurePreserving (roSwap Z u) (roLaw d L) (roLaw d L)
  rw [← act Z u]
  exact (pack d L).2.comp ((orth hg _ (roRow Z u) (gram Z u)).comp (pack d L).1)

theorem StRoDerivative_of_leaves (energy : StRoEnergyStatement)
    (quot : StRoQuotientStatement) (bound : StRoBoundStatement)
    (linear : StSmMomentStatement) (trig : StRoTrigStatement)
    (majorant : StRoMajorantStatement) (meas : StRoMeasStatement) :
    StRoDerivativeStatement := by
  intro hg p d L Z s τ f hP hf hb u
  let P := roWeight p s τ
  let a := roCoeff p Z
  let G := fun x : RoPair d L => ∑ σ, (|lin (a σ) x.1| + |lin (a σ) x.2|)
  have hG : Integrable G (roLaw d L) := majorant a fun σ => (linear hg _ (a σ)).1
  have hm := meas Z P f a hP hf hb
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (fun _ => true))
  have hbound : ∀ x r, ‖roDer Z P f a r x‖ ≤ 2 * B * G x := by
    intro x r
    rw [Real.norm_eq_abs]
    refine (bound (P (roSwap Z r x).1) (f x.1) (roForm a (roSwap Z r x).2) B
      (hP.2 _) (hB x.1)).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_)
      (mul_nonneg zero_le_two hB0)
    exact trig Z (a σ) (fun i hi => by simp only [a, roCoeff, ite_eq_right hi]) x r
  have hd : ∀ x r, HasDerivAt (fun b => roValue Z P f b x) (roDer Z P f a r x) r := by
    intro x r
    exact quot (fun b => (auxSpin p (torusK d L) (fun _ => s)).hamiltonian
      ((roSwap Z b x).1, τ)) (f x.1) (roForm a (roSwap Z r x).2) r
      (fun σ => energy p Z s τ σ x r)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := roValue Z P f) (F' := roDer Z P f a) (μ := roLaw d L) (x₀ := u)
    (bound := fun x => 2 * B * G x) (s := Set.univ) univ_mem
    (Eventually.of_forall fun r => (hm r).1.aestronglyMeasurable) (hm u).1
    (hm u).2.aestronglyMeasurable (ae_of_all _ fun x r _ => hbound x r)
    (hG.const_mul _) (ae_of_all _ fun x r _ => hd x r)

theorem StRoVelocity_of_leaves (law : StRotationLawStatement) (move : StRoMoveStatement)
    (linear : StSmMomentStatement) (norm : StRoNormStatement) (moment : StRoMomentStatement) :
    StRoVelocityStatement := by
  intro hg p d L Z P hP u
  let a := roCoeff p Z
  have hl := fun σ => linear hg _ (a σ)
  obtain ⟨hi, he⟩ := moment P a (max p.t p.γ * Z.card) hP (fun σ => (hl σ).2.1)
    (fun σ => (hl σ).2.2.trans_le (norm p Z σ))
  obtain ⟨hi', he'⟩ := move (roSwap Z u) (law hg Z u) (roSecond P a) hi
  exact ⟨hi', he'.trans_le he⟩

theorem StRoRate_of_leaves (diff : StRoDerivativeStatement) (vel : StRoVelocityStatement)
    (sq : StRoSquareStatement) (mxBound : StSmMaxStatement) (integ : StRoIntegrateStatement)
    (disc : StRoDiscStatement) : StRoRateStatement := by
  intro hg p d L Z s τ f hP hf hb u
  let : IsProbabilityMeasure (μ d L) := by unfold μ; infer_instance
  let P := roWeight p s τ
  let D := roDer Z P f (roCoeff p Z) u
  let V := roSecond P (roCoeff p Z) ∘ roSwap Z u
  let U := fun x : RoPair d L => mx f x.1 ^ 2
  obtain ⟨hiD, hd⟩ := diff hg p Z s τ f hP hf hb u
  obtain ⟨hiV, hv⟩ := vel hg p Z P hP u
  obtain ⟨_, _, hm, hi⟩ := mxBound f hf hb
  have hU : (∫ x, U x ∂roLaw d L) = rmsF f ^ 2 := by
    unfold roLaw rmsF U
    rw [integral_fun_fst (fun w => mx f w ^ 2), probReal_univ, one_smul,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hq := integ D V U hiD hiV (hi.comp_fst (μ d L)) fun x =>
    sq (P (roSwap Z u x).1) (f x.1) (roForm (roCoeff p Z) (roSwap Z u x).2) (mx f x.1)
      (hP.2 _) (hm x.1)
  rw [hU] at hq
  exact ⟨_, hd, disc _ _ _ _ _ (p.ht.le.trans (le_max_left _ _))
    (Nat.cast_nonneg _) (Real.sqrt_nonneg _) hv hq⟩

theorem StRoExchange_of_leaves (law : StRotationLawStatement) (move : StRoMoveStatement)
    (meas : StRoMeasStatement) (fubini : StRoFubiniStatement) (flip : StRoFlipStatement) :
    StRoExchangeStatement := by
  intro hg d L Z u P f hP hf hb
  rw [fubini Z u P f hP hf hb]
  have hi := (meas Z P f (fun _ => 0) hP hf hb u).1
  exact (integral_congr_ae (ae_of_all _ fun x => (flip Z u P f x).symm)).trans
    (move (roSwap Z u) (law hg Z u) _ hi).2

theorem StRoFixed_of_leaves (exchange : StRoExchangeStatement) (zero : StRoZeroStatement)
    (rate : StRoRateStatement) : StRoFixedStatement := by
  intro hg p d L Z θ s τ f hθ hP hf hb
  let A := roAvg Z (roWeight p s τ) f
  let C := Real.sqrt (max p.t p.γ) * Real.sqrt Z.card * rmsF f
  have hA : ∀ u, HasDerivAt A (deriv A u) u ∧ ‖deriv A u‖ ≤ C := by
    intro u
    obtain ⟨D, hd, hD⟩ := rate hg p Z s τ f hP hf hb u
    have hd' : HasDerivAt A D u := hd
    rw [hd'.deriv, Real.norm_eq_abs]
    exact ⟨hd', hD⟩
  have hle := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := θ)
    (fun u _ => (hA u).1.hasDerivWithinAt) (fun u _ => (hA u).2) θ (right_mem_Icc.mpr hθ)
  rw [exchange hg Z θ _ _ hP hf hb, ← zero Z _ _ hP hf hb]
  rw [Real.norm_eq_abs, sub_zero] at hle
  exact hle.trans_eq (by unfold C; ac_rfl)

theorem StRotation_of_leaves (weights : StWeightStatement) (law : StRotationLawStatement)
    (linear : StSmMomentStatement) (mxBound : StSmMaxStatement)
    (move : StRoMoveStatement) (norm : StRoNormStatement) (energy : StRoEnergyStatement)
    (quot : StRoQuotientStatement) (bound : StRoBoundStatement) (sq : StRoSquareStatement)
    (trig : StRoTrigStatement) (majorant : StRoMajorantStatement) (meas : StRoMeasStatement)
    (moment : StRoMomentStatement) (integ : StRoIntegrateStatement) (disc : StRoDiscStatement)
    (sm : StRoSmoothStatement) (fubini : StRoFubiniStatement) (flip : StRoFlipStatement)
    (zero : StRoZeroStatement) (tree : StRoTreeStatement) : StRotationStatement := by
  have diff := StRoDerivative_of_leaves energy quot bound linear trig majorant meas
  have vel := StRoVelocity_of_leaves law move linear norm moment
  have rate := StRoRate_of_leaves diff vel sq mxBound integ disc
  have exchange := StRoExchange_of_leaves law move meas fubini flip
  have fixed := StRoFixed_of_leaves exchange zero rate
  intro hg p d L _ Z θ s f hθ _ hw hf hb
  let : IsProbabilityMeasure (treeLaw d L) := by
    unfold treeLaw Cascade.markedLaw
    infer_instance
  have hp : ∀ e : Env d L, roProb (wt p s e) := weights p s
  have hP : ∀ τ : Tree d L, roKernel (roWeight p s τ) := fun τ =>
    ⟨fun σ => (hw σ).comp (measurable_id.prodMk (measurable_const (a := τ))), fun w => hp (w, τ)⟩
  obtain ⟨hsm, hsb⟩ := sm Z θ f hf hb
  obtain ⟨his, hes⟩ := tree p s _ hw hp hsm hsb
  obtain ⟨hi, he⟩ := tree p s f hw hp
    (fun σ => hf.comp (measurable_id.prodMk (measurable_const (a := σ)))) hb
  rw [hes, he, ← integral_sub his hi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := Real.sqrt (max p.t p.γ) * θ * Real.sqrt Z.card * rmsF f) ?_).trans_eq ?_
  · exact ae_of_all _ fun τ => by
      rw [Real.norm_eq_abs]
      exact fixed hg p Z θ s τ f hθ.1.le (hP τ) hf hb
  · rw [probReal_univ, mul_one]

end Parisi
