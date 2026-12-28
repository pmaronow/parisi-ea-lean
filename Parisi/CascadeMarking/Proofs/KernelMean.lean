module
public import Parisi.CascadeMarking.Statements.Ratio

open MeasureTheory Parisi.Cascade OAI.IsingPerceptron

namespace Parisi.CascadeMarking.Proofs

private lemma measurable_leafExp {r : ℕ} {T : Type} [MeasurableSpace T] [Nonempty T]
    (b : ℕ → ℝ) (μ : ℕ → Law T) (X : (Fin r → T) → ℝ) (hready : Ready r b μ X)
    (s : Fin r → T) :
    Measurable (fun v : NoiseLeaf T r =>
      ENNReal.ofReal (Real.exp (noiseLeafTerminal r (value r b μ X) (writeMark r) s v))) := by
  have hT := measurable_noiseLeafTerminal r (A := T) (S := Fin r → T)
    (X := value r b μ X) (u := writeMark r) (fun i => hready.1 i) hready.2.1
  exact (hT.comp (measurable_const.prodMk measurable_id)).exp.ennreal_ofReal

private lemma leafIntegral_eq_pathIntegral {r : ℕ} {T : Type} [MeasurableSpace T] [Nonempty T]
    (b : ℕ → ℝ) (μ : ℕ → Law T) (X : (Fin r → T) → ℝ) (hready : Ready r b μ X)
    (s : Fin r → T) (P : Packing r b) (p : Forest r × Marks r T)
    (hmp : MeasurePreserving (readLeaf P p) (weights (cut r b) p.1).toMeasure
      (noiseLeafKernel T r (joined P p)))
    (hterm : ∀ α, noiseLeafTerminal r (value r b μ X) (writeMark r) s (readLeaf P p α) =
      X (pathMarks α p.2)) :
    leafIntegral r b μ X s (joined P p) =
      ∫⁻ α, ENNReal.ofReal (Real.exp (X (pathMarks α p.2)))
        ∂(weights (cut r b) p.1).toMeasure := by
  have key := hmp.lintegral_comp (measurable_leafExp b μ X hready s)
  simp only [hterm] at key
  exact key.symm

public theorem KernelMean : Parisi.CascadeMarking.KernelMeanStatement := by
  intro r T _ _ b μ X hready s P p hgood hmp hterm
  have hint : Integrable (fun α => Real.exp (X (pathMarks α p.2)))
      (weights (cut r b) p.1).toMeasure := hgood.1
  have hnonneg : 0 ≤ᵐ[(weights (cut r b) p.1).toMeasure]
      (fun α => Real.exp (X (pathMarks α p.2))) :=
    Filter.Eventually.of_forall (fun α => (Real.exp_pos _).le)
  rw [leafIntegral_eq_pathIntegral b μ X hready s P p hmp hterm]
  unfold markedSum
  exact (integral_eq_lintegral_of_nonneg_ae hnonneg hint.aestronglyMeasurable).symm

end Parisi.CascadeMarking.Proofs
