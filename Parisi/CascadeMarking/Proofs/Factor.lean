module
public import Parisi.CascadeMarking.Statements.Ratio

namespace Parisi.CascadeMarking.Proofs

open MeasureTheory OAI.IsingPerceptron Parisi.Cascade
open scoped ENNReal

private lemma cascadeExponents_of_validLevels {r : ℕ} {b : ℕ → ℝ}
    (hb : ValidLevels (Parisi.CascadeMarking.cut r b)) : CascadeExponents r b := by
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · exact Set.mem_Ioo.mp (hb.2 ⟨i, hi⟩)
  · exact hb.1 (show (⟨i, lt_trans hij hj⟩ : Fin r) < ⟨j, hj⟩ from hij)

private lemma total_pos_lt_top {T : Type} [MeasurableSpace T] [Nonempty T] {r : ℕ}
    {t : NoiseTree T r} (ht : GoodNoiseTree T r t) :
    0 < noiseTreeTotal T r t ∧ noiseTreeTotal T r t < ∞ := by
  cases r with
  | zero => simp [noiseTreeTotal, rawTreeTotal]
  | succ n => exact (ht : _ ∧ _).1

public theorem Factor : Parisi.CascadeMarking.FactorStatement := by
  intro r T _ _ b μ X hb ready s
  have hE := cascadeExponents_of_validLevels hb
  have hgood := noiseCascade_good T r b hE μ
  have hfac := noiseTreeFactor_leafIntegral r b hE μ (X := value r b μ X)
    (u := writeMark r) ready.1 ready.2.1 s
  filter_upwards [hgood, hfac] with t hg hf
  obtain ⟨h0, htop⟩ := total_pos_lt_top hg
  have hne : (noiseTreeTotal T r t).toReal ≠ 0 :=
    (ENNReal.toReal_pos_iff.mpr ⟨h0, htop⟩).ne'
  refine ⟨hg, ⟨h0, htop⟩, ?_⟩
  unfold Parisi.CascadeMarking.ratio Parisi.CascadeMarking.leafIntegral
  rw [hf, ENNReal.toReal_mul]
  exact mul_div_cancel_left₀ _ hne

end Parisi.CascadeMarking.Proofs
