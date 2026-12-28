module
public import Parisi.PinSeries.Statements.Finite

namespace Parisi.PinSeries.Proofs

open MeasureTheory Set

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev pinSplit (B : Finset V) :=
  Equiv.piEquivPiSubtypeProd (fun x : V => x ∈ B) (fun _ : V => Bool)

private abbrev pinTrue (B : Finset V) : {x // x ∈ B} → Bool := fun _ => true

omit [Fintype V] in
private theorem symm_pin_free (B : Finset V) (a : {x // x ∈ B} → Bool)
    (b : {x // x ∉ B} → Bool) (x : V) (hx : x ∉ B) :
    (pinSplit B).symm (a, b) x = b ⟨x, hx⟩ := by
  simp [pinSplit, Equiv.piEquivPiSubtypeProd_symm_apply, hx]

omit [Fintype V] in
private theorem symm_pin_pinned (B : Finset V) (a : {x // x ∈ B} → Bool)
    (b : {x // x ∉ B} → Bool) (x : V) (hx : x ∈ B) :
    (pinSplit B).symm (a, b) x = a ⟨x, hx⟩ := by
  simp [pinSplit, Equiv.piEquivPiSubtypeProd_symm_apply, hx]

omit [Fintype V] in

private theorem mem_pin_symm (B : Finset V) (a : {x // x ∈ B} → Bool)
    (b : {x // x ∉ B} → Bool) :
    (pinSplit B).symm (a, b) ∈ pinEvent B ↔ a = pinTrue B := by
  constructor
  · intro h
    funext ⟨x, hx⟩
    have hx' := h x hx
    rw [symm_pin_pinned B a b x hx] at hx'
    exact hx'
  · intro h x hx
    rw [symm_pin_pinned B a b x hx, h]

private theorem sum_eq_card_mul_pin (B : Finset V) (g : (V → Bool) → ℝ)
    (hg : ∀ σ τ : V → Bool, (∀ x ∉ B, σ x = τ x) → g σ = g τ) :
    ∑ σ, g σ = (2:ℝ) ^ B.card * ∑ σ, (pinEvent B).indicator g σ := by
  classical
  have hinv : ∀ (a : {x // x ∈ B} → Bool) (b : {x // x ∉ B} → Bool),
      g ((pinSplit B).symm (a, b)) = g ((pinSplit B).symm (pinTrue B, b)) := by
    intro a b
    apply hg
    intro x hx
    rw [symm_pin_free B a b x hx, symm_pin_free B (pinTrue B) b x hx]
  have hind : ∀ (a : {x // x ∈ B} → Bool) (b : {x // x ∉ B} → Bool),
      (pinEvent B).indicator g ((pinSplit B).symm (a, b)) =
        if a = pinTrue B then g ((pinSplit B).symm (pinTrue B, b)) else 0 := by
    intro a b
    by_cases ha : a = pinTrue B
    · rw [Set.indicator_of_mem ((mem_pin_symm B a b).2 ha)]
      simp only [ha, ↓reduceIte]
    · rw [Set.indicator_of_notMem (fun h => ha ((mem_pin_symm B a b).1 h))]
      simp only [ha, ↓reduceIte]
  have hfree : ∀ a : {x // x ∈ B} → Bool,
      ∑ b, (pinEvent B).indicator g ((pinSplit B).symm (a, b)) =
        if a = pinTrue B then ∑ b, g ((pinSplit B).symm (pinTrue B, b)) else 0 := by
    intro a
    by_cases ha : a = pinTrue B
    · simp [hind, ha]
    · simp [hind, ha]
  have hsum_split : ∑ σ, g σ =
      ∑ a : {x // x ∈ B} → Bool, ∑ b : {x // x ∉ B} → Bool,
        g ((pinSplit B).symm (a, b)) := by
    rw [← Equiv.sum_comp (pinSplit B).symm g, Fintype.sum_prod_type]
  have hR : ∑ σ, (pinEvent B).indicator g σ =
      ∑ b : {x // x ∉ B} → Bool, g ((pinSplit B).symm (pinTrue B, b)) := by
    calc ∑ σ, (pinEvent B).indicator g σ
        = ∑ a : {x // x ∈ B} → Bool, ∑ b : {x // x ∉ B} → Bool,
            (pinEvent B).indicator g ((pinSplit B).symm (a, b)) := by
          rw [← Equiv.sum_comp (pinSplit B).symm ((pinEvent B).indicator g),
            Fintype.sum_prod_type]
      _ = ∑ a : {x // x ∈ B} → Bool,
            if a = pinTrue B then ∑ b, g ((pinSplit B).symm (pinTrue B, b)) else 0 :=
          Finset.sum_congr rfl fun a _ => hfree a
      _ = ∑ b : {x // x ∉ B} → Bool, g ((pinSplit B).symm (pinTrue B, b)) := by
          simp
  have hcardA : ((Fintype.card ({x // x ∈ B} → Bool) : ℕ) : ℝ) = (2:ℝ) ^ B.card := by
    simp [Fintype.card_bool]
  calc ∑ σ, g σ
      = ∑ a : {x // x ∈ B} → Bool, ∑ b : {x // x ∉ B} → Bool,
          g ((pinSplit B).symm (a, b)) := hsum_split
    _ = ∑ a : {x // x ∈ B} → Bool, ∑ b : {x // x ∉ B} → Bool,
          g ((pinSplit B).symm (pinTrue B, b)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hinv a b
    _ = ((Fintype.card ({x // x ∈ B} → Bool) : ℕ) : ℝ) *
          ∑ b : {x // x ∉ B} → Bool, g ((pinSplit B).symm (pinTrue B, b)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2:ℝ) ^ B.card * ∑ σ, (pinEvent B).indicator g σ := by
        rw [hcardA, hR]

private theorem real_eq_sum_indicator (μ : Measure (V → Bool)) [IsFiniteMeasure μ]
    (S : Set (V → Bool)) :
    μ.real S = ∑ σ, S.indicator (fun τ => μ.real {τ}) σ := by
  classical
  calc μ.real S = μ.real (↑(Finset.univ.filter (fun σ => σ ∈ S)) : Set (V → Bool)) := by
        congr 1
        ext x
        simp
    _ = ∑ b ∈ Finset.univ.filter (fun σ => σ ∈ S), μ.real {b} :=
        (sum_measureReal_singleton _).symm
    _ = ∑ σ, if σ ∈ S then μ.real {σ} else 0 := Finset.sum_filter _ _
    _ = ∑ σ, S.indicator (fun τ => μ.real {τ}) σ :=
        Finset.sum_congr rfl fun σ _ => by simp [Set.indicator_apply]

private theorem boltzmann_real_singleton (H : (V → Bool) → ℝ) (σ : V → Bool) :
    (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / ∑ y, Real.exp (H y) := by
  unfold boltzmann
  simp only [measureReal_def]
  simp
  positivity

omit [Fintype V] [DecidableEq V] in
open scoped Classical in

private theorem cond_real_singleton (μ : Measure (V → Bool)) [IsFiniteMeasure μ]
    (S : Set (V → Bool)) (hS : MeasurableSet S) (σ : V → Bool) :
    (ProbabilityTheory.cond μ S).real {σ} =
      if σ ∈ S then (μ.real S)⁻¹ * μ.real {σ} else 0 := by
  simp only [measureReal_def]
  rw [ProbabilityTheory.cond_apply hS]
  by_cases hσ : σ ∈ S
  · simp only [hσ, ↓reduceIte]
    rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hσ),
      ENNReal.toReal_mul, ENNReal.toReal_inv]
  · simp only [hσ, ↓reduceIte]
    have hempty : S ∩ {σ} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx hxσ
      exact hσ (hxσ ▸ hx)
    rw [hempty, measure_empty, mul_zero, ENNReal.toReal_zero]

private theorem pin_main (B : Finset V) (H : (V → Bool) → ℝ)
    (hH : ∀ σ τ : V → Bool, (∀ x ∉ B, σ x = τ x) → H σ = H τ) :
    (boltzmann H).toMeasure.real (pinEvent B) = ((2:ℝ) ^ B.card)⁻¹ ∧
    ∀ f : (V → Bool) → ℝ, (∀ σ τ : V → Bool, (∀ x ∉ B, σ x = τ x) → f σ = f τ) →
      (∑ σ, (pinned (boltzmann H) B).toMeasure.real {σ} * f σ) =
        ∑ σ, (boltzmann H).toMeasure.real {σ} * f σ := by
  classical
  have hmeasS : MeasurableSet (pinEvent B) := (Set.toFinite _).measurableSet
  have hsing : ∀ σ τ : V → Bool, (∀ x ∉ B, σ x = τ x) →
      (boltzmann H).toMeasure.real {σ} = (boltzmann H).toMeasure.real {τ} := by
    intro σ τ h
    rw [boltzmann_real_singleton, boltzmann_real_singleton, hH σ τ h]
  have htot : ∑ σ, (boltzmann H).toMeasure.real {σ} = 1 := by
    have h := sum_measureReal_singleton (μ := (boltzmann H).toMeasure) Finset.univ
    simpa using h
  have hL1 := sum_eq_card_mul_pin B (fun σ => (boltzmann H).toMeasure.real {σ}) hsing
  have hpin : (boltzmann H).toMeasure.real (pinEvent B) = ((2:ℝ) ^ B.card)⁻¹ := by
    have h1 := real_eq_sum_indicator (boltzmann H).toMeasure (pinEvent B)
    have hL' : (1:ℝ) = (2:ℝ) ^ B.card * (boltzmann H).toMeasure.real (pinEvent B) := by
      calc (1:ℝ) = ∑ σ, (boltzmann H).toMeasure.real {σ} := htot.symm
        _ = (2:ℝ) ^ B.card * ∑ σ, (pinEvent B).indicator
              (fun τ => (boltzmann H).toMeasure.real {τ}) σ := hL1
        _ = (2:ℝ) ^ B.card * (boltzmann H).toMeasure.real (pinEvent B) := by rw [h1]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hL'.symm)
  have hne : (boltzmann H).toMeasure (pinEvent B) ≠ 0 := by
    intro h
    have h0 : (boltzmann H).toMeasure.real (pinEvent B) = 0 := by
      simp [measureReal_def, h]
    rw [hpin] at h0
    have hpos : (0:ℝ) < ((2:ℝ) ^ B.card)⁻¹ := by positivity
    linarith
  have hpinned : (pinned (boltzmann H) B).toMeasure =
      ProbabilityTheory.cond (boltzmann H).toMeasure (pinEvent B) := by
    simp only [pinned, hne, ↓reduceDIte]
    rfl
  refine ⟨hpin, fun f hf => ?_⟩
  have hpt : ∀ σ, (pinned (boltzmann H) B).toMeasure.real {σ} * f σ =
      ((boltzmann H).toMeasure.real (pinEvent B))⁻¹ *
        (pinEvent B).indicator (fun τ => (boltzmann H).toMeasure.real {τ} * f τ) σ := by
    intro σ
    rw [hpinned, cond_real_singleton _ _ hmeasS, Set.indicator_apply]
    split_ifs <;> ring
  have hu : ∀ σ τ : V → Bool, (∀ x ∉ B, σ x = τ x) →
      (fun τ => (boltzmann H).toMeasure.real {τ} * f τ) σ =
        (fun τ => (boltzmann H).toMeasure.real {τ} * f τ) τ := by
    intro σ τ h
    simp only
    rw [hsing σ τ h, hf σ τ h]
  have hL := sum_eq_card_mul_pin B (fun τ => (boltzmann H).toMeasure.real {τ} * f τ) hu
  rw [Finset.sum_congr rfl (fun σ _ => hpt σ), ← Finset.mul_sum, hpin, inv_inv]
  exact hL.symm

public theorem PsZeroSpin : Parisi.PsZeroSpinStatement := by
  unfold Parisi.PsZeroSpinStatement
  intro _hSK d L B H hH
  exact pin_main B H hH

end Parisi.PinSeries.Proofs
