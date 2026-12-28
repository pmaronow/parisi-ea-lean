module
public import Parisi.AuxPath.Statements.IPMark

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
open scoped ENNReal ContDiff
open Parisi Parisi.Spatial Parisi.AuxPath.IP

private lemma exponent_eq {d : Dim} (j i : ℕ) (hj : j + 1 + i = depth d) :
    ((levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) / levels d = ipExponent d i := by
  have h2 : ((j + 1 : ℕ) : ℝ) + (i : ℝ) = (depth d : ℝ) := by
    rw [← Nat.cast_add, hj]
  have hl : (levels d : ℝ) = (depth d : ℝ) + 1 := by
    simp [levels]
  unfold ipExponent
  rw [hl]
  congr 1
  linarith

private lemma ipExponent_pos' (d : Dim) (i : ℕ) : 0 < ipExponent d i := by
  have hlev : (0 : ℝ) < (levels d : ℝ) := by
    unfold levels
    positivity
  unfold ipExponent
  exact div_pos (by positivity) hlev

private lemma pow_normalize {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → ℝ) (m c : ℝ) (hm : 0 < m) (hint : Integrable (fun y => Real.exp (m * f y)) μ)
    (hc : c = Real.log (∫ y, Real.exp (m * f y) ∂μ) / m) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (f y - c) ^ m) ∂μ) = 1 := by
  have hI : 0 < ∫ y, Real.exp (m * f y) ∂μ :=
    integral_exp_pos (f := fun y => m * f y) hint
  have hpt : ∀ y, ENNReal.ofReal (Real.exp (f y - c) ^ m)
      = ENNReal.ofReal (Real.exp (m * f y) / (∫ y, Real.exp (m * f y) ∂μ)) := by
    intro y
    congr 1
    have e : (f y - c) * m = m * f y - Real.log (∫ y, Real.exp (m * f y) ∂μ) := by
      rw [hc, sub_mul, div_mul_cancel₀ _ hm.ne']
      ring
    rw [← Real.exp_mul, e, Real.exp_sub, Real.exp_log hI]
  have hfi : Integrable (fun y => Real.exp (m * f y) / (∫ y, Real.exp (m * f y) ∂μ)) μ :=
    hint.div_const _
  have hnn : 0 ≤ᵐ[μ] (fun y => Real.exp (m * f y) / (∫ y, Real.exp (m * f y) ∂μ)) :=
    ae_of_all _ (fun y => (div_pos (Real.exp_pos _) hI).le)
  refine (lintegral_congr hpt).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn]
  rw [integral_div, div_self hI.ne', ENNReal.ofReal_one]

private lemma backward_cont {d : Dim} {L : Side}
    (hC : ∀ (s : ℝ) (j : ℕ), j ≤ depth d →
      ContDiff ℝ ∞ (fun w : Energy d L × Vec d L => backward w.1 s j w.2))
    (H : Energy d L) (s : ℝ) (j : ℕ) (hj : j ≤ depth d) :
    Continuous (fun x : Vec d L => backward H s j x) := by
  have h1 : Continuous (fun x : Vec d L => ((H, x) : Energy d L × Vec d L)) :=
    continuous_const.prodMk continuous_id
  exact (hC s j hj).continuous.comp h1

private lemma updateField_continuous (d : Dim) (L : Side) (s : ℝ) (i : ℕ) :
    Continuous (fun p : Vec d L × Vec d L => updateField d L s i p) := by
  by_cases h : i < depth d
  · have e : (fun p : Vec d L × Vec d L => updateField d L s i p)
        = fun p => fun a => p.1 a + s * Real.sqrt (delta d) * p.2 a := by
      funext p
      simp only [updateField, h, ↓reduceIte]
    rw [e]
    apply continuous_pi
    intro a
    exact ((continuous_apply a).comp continuous_fst).add
      (continuous_const.mul ((continuous_apply a).comp continuous_snd))
  · have e : (fun p : Vec d L × Vec d L => updateField d L s i p) = fun p => p.1 := by
      funext p
      simp only [updateField, h, ↓reduceIte]
    rw [e]
    exact continuous_fst

private lemma mult_continuous {d : Dim} {L : Side}
    (hC : ∀ (s : ℝ) (j : ℕ), j ≤ depth d →
      ContDiff ℝ ∞ (fun w : Energy d L × Vec d L => backward w.1 s j w.2))
    (H : Energy d L) (s : ℝ) (i : ℕ) : Continuous (mult H s i) := by
  have hA : Continuous (fun p : Vec d L × Vec d L =>
      continuation H s (i + 1) (updateField d L s i p)) :=
    (backward_cont hC H s (depth d - (i + 1)) (Nat.sub_le _ _)).comp
      (updateField_continuous d L s i)
  have hB : Continuous (fun p : Vec d L × Vec d L => continuation H s i p.1) :=
    (backward_cont hC H s (depth d - i) (Nat.sub_le _ _)).comp continuous_fst
  exact Real.continuous_exp.comp (hA.sub hB)

private lemma norm_step {d : Dim} {L : Side} (H : Energy d L) (s : ℝ) (i j : ℕ)
    (hj : j + 1 + i = depth d)
    (hint : ∀ x : Vec d L, Integrable (fun y : Vec d L => Real.exp
      ((((levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) / levels d) *
        backward H s j (fun a => x a + s * Real.sqrt (delta d) * y a)))
        (iid (Torus d L)).toMeasure)
    (x : Vec d L) :
    (∫⁻ y, ENNReal.ofReal (mult H s i (x, y) ^ ipExponent d i)
      ∂(iid (Torus d L)).toMeasure) = 1 := by
  have hi : i < depth d := by omega
  have e1 : depth d - (i + 1) = j := by omega
  have e2 : depth d - i = j + 1 := by omega
  have hu : ∀ y : Vec d L, updateField d L s i (x, y)
      = fun a => x a + s * Real.sqrt (delta d) * y a := fun y => by
    simp only [updateField, hi, ↓reduceIte]
  have hmult : ∀ y : Vec d L, mult H s i (x, y)
      = Real.exp (backward H s j (fun a => x a + s * Real.sqrt (delta d) * y a)
          - backward H s (j + 1) x) := fun y => by
    dsimp only [mult, continuation]
    rw [hu y, e1, e2]
  have hpos : 0 < ((levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) / levels d := by
    rw [exponent_eq j i hj]
    exact ipExponent_pos' d i
  have hpt : ∀ y : Vec d L, ENNReal.ofReal (mult H s i (x, y) ^ ipExponent d i)
      = ENNReal.ofReal (Real.exp
          ((fun y : Vec d L => backward H s j (fun a => x a + s * Real.sqrt (delta d) * y a)) y
            - backward H s (j + 1) x)
          ^ (((levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) / levels d)) := fun y => by
    rw [hmult y, ← exponent_eq j i hj]
  refine (lintegral_congr hpt).trans ?_
  exact pow_normalize (iid (Torus d L)).toMeasure
    (fun y : Vec d L => backward H s j (fun a => x a + s * Real.sqrt (delta d) * y a))
    (((levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) / levels d) (backward H s (j + 1) x)
    hpos (hint x) rfl

public theorem auxPathIPMult : Parisi.auxPathIPMultStatement := by
  unfold Parisi.auxPathIPMultStatement
  intro hs d L H s _
  unfold smoothInput at hs
  obtain ⟨hC, hI⟩ := hs d L
  unfold normalizedMult
  refine ⟨fun i => (mult_continuous hC H s i).measurable,
    fun i => (updateField_continuous d L s i).measurable, fun i x y => ?_, fun i x => ?_⟩
  · unfold mult
    exact Real.exp_pos _
  · by_cases hi : i < depth d
    · exact norm_step H s i (depth d - (i + 1)) (by omega)
        (fun x' => hI s (depth d - (i + 1)) (by omega) H x') x
    · have e1 : depth d - (i + 1) = 0 := by omega
      have e2 : depth d - i = 0 := by omega
      have hu0 : ∀ y : Vec d L, updateField d L s i (x, y) = x := fun y => by
        simp only [updateField, hi, ↓reduceIte]
      have hmult1 : ∀ y : Vec d L, mult H s i (x, y) = 1 := fun y => by
        dsimp only [mult, continuation]
        rw [hu0 y, e1, e2, sub_self, Real.exp_zero]
      simp only [hmult1, Real.one_rpow, ENNReal.ofReal_one, lintegral_const, measure_univ,
        mul_one]

end Parisi.AuxPath.Proofs
