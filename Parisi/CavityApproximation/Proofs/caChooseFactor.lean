module
public import Parisi.CavityApproximation.Statements.Selection

namespace Parisi.CavityApproximation.Proofs

public theorem caChooseFactor : Parisi.caChooseFactorStatement := by
  intro nr hcov p C n
  obtain ⟨F, hFc, hFrow⟩ := (nr (Fin n)).1
  have hcovC : Continuous (Parisi.caCov (C := C) p n) := (hcov p C n).1
  have hmaps : Set.MapsTo (Parisi.caCov (C := C) p n) {R : Parisi.Overlaps C | Parisi.Gram R}
      {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef} :=
    fun R hR => ((hcov p C n).2 R hR).1
  have hc : ContinuousOn (fun R : Parisi.Overlaps C => F (Parisi.caCov (C := C) p n R))
      {R : Parisi.Overlaps C | Parisi.Gram R} :=
    hFc.comp hcovC.continuousOn hmaps
  refine ⟨F ∘ Parisi.caCov (C := C) p n, ?_⟩
  unfold Parisi.caFactor
  refine ⟨hc, fun R hR => ?_⟩
  unfold Parisi.caRows
  intro i k
  exact hFrow (Parisi.caCov (C := C) p n R) ((hcov p C n).2 R hR).1 i k

end Parisi.CavityApproximation.Proofs
