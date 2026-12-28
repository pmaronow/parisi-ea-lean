module
public import Parisi.CavityApproximation.Statements.Kernel

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory Parisi Cascade

private lemma caF_measurable {n : ℕ} (h : ℝ) : Measurable (caF (n := n) h) := by
  unfold caF
  fun_prop

public theorem caRepresentation : Parisi.caRepresentationStatement := by
  unfold Parisi.caRepresentationStatement
  intro hBind hFacts p C P n h hInt
  obtain ⟨hRead, _hBlock, hKer, hProb, _hMix⟩ := hFacts p C n
  obtain ⟨hA, hB, hC⟩ :=
    hBind (Overlaps C) (CaVec n) P (caKernel (C := C) p n) hKer hProb (caF h) hInt

  have hEq : ∀ R : Overlaps C,
      ∫ y, caF h y ∂caKernel (C := C) p n R = ∫ y, caF h (caRead y) ∂blockNormal p R n := by
    intro R
    unfold caKernel
    exact integral_map hRead.aemeasurable (caF_measurable h).aestronglyMeasurable

  have hA' : ∀ᵐ R ∂P.toMeasure,
      Integrable (fun y => caF h (caRead y)) (blockNormal p R n) := by
    filter_upwards [hA] with R hR
    unfold caKernel at hR
    exact (integrable_map_measure (caF_measurable h).aestronglyMeasurable
      hRead.aemeasurable).1 hR
  have hB' : Integrable (fun R => ∫ y, caF h (caRead y) ∂blockNormal p R n) P.toMeasure := by
    simpa only [hEq] using hB
  have hC' : cavityN p P n h = ∫ y, caF h y ∂caMix p P n := by
    have h1 : cavityN p P n h =
        ∫ R, ∫ y, caF h (caRead y) ∂blockNormal p R n ∂P.toMeasure := rfl
    have h2 : ∫ y, caF h y ∂caMix p P n =
        ∫ R, ∫ y, caF h y ∂caKernel (C := C) p n R ∂P.toMeasure := hC
    rw [h1, h2]
    simp only [hEq]
  exact ⟨hA', hB', hC'⟩

end Parisi.CavityApproximation.Proofs
