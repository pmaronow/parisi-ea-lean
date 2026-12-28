module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory ProbabilityTheory
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in

private lemma mem_pinEvent_iff (B : Finset V) (σ : Parisi.Spin V) :
    σ ∈ Parisi.pinEvent B ↔ Parisi.PC.Mom.negSet B σ = ∅ := by
  simp [Parisi.pinEvent, Parisi.PC.Mom.negSet, Finset.filter_eq_empty_iff]

omit [Fintype V] [DecidableEq V] in

private lemma negSet_allTrue (B : Finset V) :
    Parisi.PC.Mom.negSet B (fun _ => true) = ∅ := by
  simp [Parisi.PC.Mom.negSet]

private lemma pinEvent_eq_coe (B : Finset V) :
    Parisi.pinEvent B = (↑(Finset.univ.filter
      (fun σ : Parisi.Spin V => Parisi.PC.Mom.negSet B σ = ∅)) : Set (Parisi.Spin V)) := by
  ext σ
  simp [mem_pinEvent_iff]

private lemma measureReal_pinEvent (μ : Measure (Parisi.Spin V)) [IsFiniteMeasure μ]
    (B : Finset V) :
    μ.real (Parisi.pinEvent B) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Parisi.Spin V => Parisi.PC.Mom.negSet B σ = ∅),
        μ.real {σ} := by
  rw [pinEvent_eq_coe, sum_measureReal_singleton]

omit [Fintype V] [DecidableEq V] in

private lemma cond_measureReal_apply (μ : Measure (Parisi.Spin V))
    {s t : Set (Parisi.Spin V)} (hs : MeasurableSet s) :
    (ProbabilityTheory.cond μ s).real t = μ.real (s ∩ t) / μ.real s := by
  simp only [measureReal_def]
  rw [cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

private lemma pinned_atom (H : Parisi.Spin V → ℝ) (B : Finset V)
    (G : Parisi.Law (Parisi.Spin V)) (hZ : 0 < Parisi.partition H)
    (hG : ∀ σ, Parisi.PC.Mom.atom σ G = Real.exp (H σ) / Parisi.partition H) :
    0 < G.toMeasure (Parisi.pinEvent B) ∧
      ∀ σ, Parisi.PC.Mom.atom σ (Parisi.pinned G B) = Parisi.PC.Mom.weight B H σ := by
  have hsing : ∀ σ, G.toMeasure.real {σ} = Real.exp (H σ) / Parisi.partition H :=
    fun σ => hG σ
  have hmeas : MeasurableSet (Parisi.pinEvent B) := (Set.toFinite _).measurableSet
  have hTpos : 0 < ∑ ρ ∈ Finset.univ.filter (fun σ : Parisi.Spin V =>
      Parisi.PC.Mom.negSet B σ = ∅), Real.exp (H ρ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _)
      ⟨fun _ => true, Finset.mem_filter.2 ⟨Finset.mem_univ _, negSet_allTrue B⟩⟩
  have hE : G.toMeasure.real (Parisi.pinEvent B) =
      (∑ ρ ∈ Finset.univ.filter (fun σ : Parisi.Spin V => Parisi.PC.Mom.negSet B σ = ∅),
        Real.exp (H ρ)) / Parisi.partition H := by
    rw [measureReal_pinEvent, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => hsing σ
  have hEpos : 0 < G.toMeasure.real (Parisi.pinEvent B) := by
    rw [hE]
    exact div_pos hTpos hZ
  have hne : G.toMeasure (Parisi.pinEvent B) ≠ 0 := by
    intro h
    have h0 : G.toMeasure.real (Parisi.pinEvent B) = 0 := by
      simp [measureReal_def, h]
    linarith
  have hden : ∑ ρ, (if Parisi.PC.Mom.negSet B ρ = ∅ then Real.exp (H ρ) else 0) =
      ∑ ρ ∈ Finset.univ.filter (fun σ : Parisi.Spin V => Parisi.PC.Mom.negSet B σ = ∅),
        Real.exp (H ρ) :=
    (Finset.sum_filter _ _).symm
  have hpinned : (Parisi.pinned G B).toMeasure =
      ProbabilityTheory.cond G.toMeasure (Parisi.pinEvent B) := by
    have h : Parisi.pinned G B =
        ⟨ProbabilityTheory.cond G.toMeasure (Parisi.pinEvent B),
          cond_isProbabilityMeasure hne⟩ := by
      unfold Parisi.pinned
      simp only [hne, ↓reduceDIte]
      rfl
    exact congrArg ProbabilityMeasure.toMeasure h
  refine ⟨pos_iff_ne_zero.2 hne, fun σ => ?_⟩
  unfold Parisi.PC.Mom.atom Parisi.PC.Mom.weight
  rw [hpinned, cond_measureReal_apply G.toMeasure hmeas, hden, hE]
  by_cases hneg : Parisi.PC.Mom.negSet B σ = ∅
  · have hmem : σ ∈ Parisi.pinEvent B := (mem_pinEvent_iff B σ).2 hneg
    rw [Set.inter_singleton_of_mem hmem, hsing σ]
    simp only [hneg, ↓reduceIte]
    have hZne : Parisi.partition H ≠ 0 := hZ.ne'
    have hTne := hTpos.ne'
    field_simp
  · have hmem : σ ∉ Parisi.pinEvent B := fun h => hneg ((mem_pinEvent_iff B σ).1 h)
    rw [Set.inter_singleton_of_notMem hmem, measureReal_empty, zero_div]
    simp only [hneg, ↓reduceIte, zero_div]

public theorem PCMomCondition : Parisi.PCMomConditionStatement := by
  unfold Parisi.PCMomConditionStatement
  intro V _ _ H B G hZ hG
  exact pinned_atom H B G hZ hG

end Parisi.PinCoefficients.Proofs
