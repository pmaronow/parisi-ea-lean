module
public import Parisi.Factor.Statements.Observables

namespace Parisi.Factor.Proofs

open MeasureTheory

private noncomputable def faRepKernel {V : Type} (hrep : Measurable (Parisi.replicas (X := Parisi.Spin V))) :
    ProbabilityTheory.Kernel (Parisi.Law (Parisi.Spin V)) (ℕ → Parisi.Spin V) :=
  ⟨fun G => (Parisi.replicas G).toMeasure, measurable_subtype_coe.comp hrep⟩

private theorem faRepIntegralMeas {V : Type}
    (hrep : Measurable (Parisi.replicas (X := Parisi.Spin V)))
    {f : (ℕ → Parisi.Spin V) → ℝ} (hfm : Measurable f) :
    Measurable (fun G : Parisi.Law (Parisi.Spin V) => ∫ σ, f σ ∂(Parisi.replicas G).toMeasure) := by
  have hs : StronglyMeasurable f := hfm.stronglyMeasurable
  exact (hs.integral_kernel (κ := faRepKernel hrep)).measurable

private theorem faRepIntegralBound {V : Type}
    {f : (ℕ → Parisi.Spin V) → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (G : Parisi.Law (Parisi.Spin V)) :
    |∫ σ, f σ ∂(Parisi.replicas G).toMeasure| ≤ B := by
  have hae : ∀ᵐ σ ∂(Parisi.replicas G).toMeasure, ‖f σ‖ ≤ B :=
    ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hB σ
  have h := norm_integral_le_of_norm_le_const hae
  have hone : (Parisi.replicas G).toMeasure.real Set.univ = 1 := by simp
  rw [hone, mul_one, Real.norm_eq_abs] at h
  exact h

public theorem faReplicaMeanMeas : Parisi.faReplicaMeanMeasStatement := by
  unfold Parisi.faReplicaMeanMeasStatement
  intro V _ _ f hrep hf
  unfold Parisi.faBounded at hf ⊢
  obtain ⟨hfm, B, hB⟩ := hf
  exact ⟨faRepIntegralMeas hrep hfm, B, fun G => faRepIntegralBound hB G⟩

end Parisi.Factor.Proofs
