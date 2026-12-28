module
public import Parisi.CascadeClassification.Statements.Approximation

namespace Parisi.CascadeClassification.Proofs

open MeasureTheory Filter Topology

private theorem real_map_project (μ : ProbabilityMeasure OAI.IsingPerceptron.JointArray)
    (hc : Continuous Parisi.CascadeClassification.project)
    {S : Set Parisi.Arr} (hS : MeasurableSet S) :
    (μ.map Parisi.CascadeClassification.project).toMeasure.real S =
      μ.toMeasure.real (Parisi.CascadeClassification.project ⁻¹' S) := by
  rw [ProbabilityMeasure.toMeasure_map]
  exact map_measureReal_apply hc.measurable hS

private theorem pivot_of_entry_GG (μ : ProbabilityMeasure OAI.IsingPerceptron.JointArray)
    (hc : Continuous Parisi.CascadeClassification.project)
    (hBM : Parisi.CascadeClassification.BlockMapsStatement)
    (hG : OAI.IsingPerceptron.HasEntryGhirlandaGuerra
      (fun (ω : OAI.IsingPerceptron.JointArray) (i j : ℕ) =>
        Parisi.CascadeClassification.project ω i j) μ.toMeasure) :
    Parisi.CascadeClassification.PivotEvents (μ.map Parisi.CascadeClassification.project) := by
  have hBM' : ∀ n : ℕ, Continuous (Parisi.block (C := 1) n) ∧
      ∀ j : ℕ, Continuous (fun R : Parisi.Arr => R 0 j) ∧
        Continuous (Parisi.CascadeClassification.blockPair n j) := hBM
  intro n hn A hA B hB
  have hblk : MeasurableSet (Parisi.block (C := 1) n ⁻¹' A) := (hBM' n).1.measurable hA
  have hhit : ∀ j : ℕ, MeasurableSet (Parisi.CascadeClassification.hit B j) := fun j =>
    ((hBM' n).2 j).1.measurable hB
  have hjm : ∀ j : ℕ,
      Parisi.CascadeClassification.jointMass (μ.map Parisi.CascadeClassification.project) n A B j =
        μ.toMeasure.real (Parisi.CascadeClassification.project ⁻¹'
          (Parisi.block (C := 1) n ⁻¹' A ∩ Parisi.CascadeClassification.hit B j)) :=
    fun j => real_map_project μ hc (hblk.inter (hhit j))
  have hP1 : (μ.map Parisi.CascadeClassification.project).toMeasure.real
      (Parisi.block (C := 1) n ⁻¹' A) =
      μ.toMeasure.real (Parisi.CascadeClassification.project ⁻¹'
        (Parisi.block (C := 1) n ⁻¹' A)) :=
    real_map_project μ hc hblk
  have hP2 : (μ.map Parisi.CascadeClassification.project).toMeasure.real
      (Parisi.CascadeClassification.hit B 1) =
      μ.toMeasure.real (Parisi.CascadeClassification.project ⁻¹'
        Parisi.CascadeClassification.hit B 1) :=
    real_map_project μ hc (hhit 1)
  simp only [hjm, hP1, hP2]
  exact hG n hn ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩ A hA B hB

public theorem LimitEvents : Parisi.CascadeClassification.LimitEventsStatement := by
  intro hBM hP ν μ hμ
  obtain ⟨q, -, φ, -, ht⟩ := hμ
  have hc : Continuous Parisi.CascadeClassification.project := hP
  have ht' : Tendsto (fun k => OAI.IsingPerceptron.cascadeCompactLaw (φ k)
      (OAI.IsingPerceptron.uniformExponent (φ k))
      (OAI.IsingPerceptron.uniformCellAverage q (φ k))) atTop (𝓝 μ) := ht
  have hGG := OAI.IsingPerceptron.cascadeCompact_limit_GG
    (fun k => OAI.IsingPerceptron.uniformExponent_cascade (φ k)) ht'
  exact pivot_of_entry_GG μ hc hBM (hGG.map measurable_fst)

end Parisi.CascadeClassification.Proofs
