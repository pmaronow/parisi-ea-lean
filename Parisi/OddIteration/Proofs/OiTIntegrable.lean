module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open MeasureTheory

private lemma restrict_measurable (d : Dim) (L : Side) (n : ℕ) :
    Measurable (fun σ : Parisi.Spatial.Config d L => fun a : ↥(Finset.range n) => σ a.val) :=
  measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)

private lemma finite_bound (d : Dim) (L : Side) (n : ℕ)
    (u : (↥(Finset.range n) → Spin (Torus d L)) → ℝ) :
    ∃ C : ℝ, ∀ s, ‖u s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun s => ‖u s‖)).bddAbove
  exact ⟨C, fun s => hC (Set.mem_range_self s)⟩

private lemma ambient_finite (d : Dim) (L : Side) :
    IsFiniteMeasure (Parisi.Spatial.ambient d L) := by
  unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

public theorem OiTIntegrable : Parisi.oiTIntegrableStatement := by
  intro hPrefix hRep d L n f hf
  obtain ⟨u, hu⟩ := hPrefix d L n f hf
  have hf' : f = fun σ => u (fun a => σ a.val) := funext hu
  subst hf'
  have hu_meas : Measurable u := measurable_of_finite u
  have hf_meas : Measurable (fun σ : Parisi.Spatial.Config d L => u (fun a => σ a.val)) :=
    hu_meas.comp (restrict_measurable d L n)
  obtain ⟨C, hC⟩ := finite_bound d L n u
  have hbound : ∀ σ : Parisi.Spatial.Config d L, ‖u (fun a => σ a.val)‖ ≤ C :=
    fun σ => hC _
  have hΦ := hRep d L (Finset.range n) u
  have hfin := ambient_finite d L
  refine ⟨fun G => Integrable.of_bound hf_meas.aestronglyMeasurable C (ae_of_all _ hbound), ?_⟩
  intro G hG
  have hmeas : Measurable (fun ω => ∫ σ, u (fun a => σ a.val) ∂(replicas (G ω)).toMeasure) :=
    hΦ.comp hG
  have hint : ∀ ω, ‖∫ σ, u (fun a => σ a.val) ∂(replicas (G ω)).toMeasure‖ ≤ C := by
    intro ω
    have h := norm_integral_le_of_norm_le_const
      (μ := (replicas (G ω)).toMeasure)
      (f := fun σ => u (fun a => σ a.val)) (ae_of_all _ hbound)
    have h1 : (replicas (G ω)).toMeasure.real Set.univ = 1 := by simp
    rw [h1, mul_one] at h
    exact h
  exact Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ hint)

end Parisi.OddIteration.Proofs
