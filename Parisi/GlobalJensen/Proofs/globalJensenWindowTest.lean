module
public import Parisi.GlobalJensen.Statements.Integration

namespace Parisi.GlobalJensen.Proofs

open MeasureTheory

private theorem windowCoord_continuous {V : Type} (A : Parisi.Window V)
    (hA : Continuous (Parisi.window A)) (i j : ℕ) :
    Continuous (fun σ : ℕ → Parisi.Spin V => Parisi.window A σ i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp hA)

private theorem sq_diff_le_four (w q : ℝ) (hw1 : -1 ≤ w) (hw2 : w ≤ 1)
    (hq1 : 0 ≤ q) (hq2 : q ≤ 1) :
    ‖(w - q) ^ 2‖ ≤ 4 := by
  have h1 : 0 ≤ 2 - (w - q) := by linarith
  have h2 : 0 ≤ 2 + (w - q) := by linarith
  have h3 : 0 ≤ (2 - (w - q)) * (2 + (w - q)) := mul_nonneg h1 h2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [h3]

public theorem globalJensenWindowTest : Parisi.globalJensenWindowTestStatement := by
  intro V hV A hA i j q
  dsimp only
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun σ : ℕ → Parisi.Spin V =>
        ((Parisi.window A σ i j).val - q.val) ^ 2) :=
      (((continuous_subtype_val.comp (windowCoord_continuous A hA i j)).sub
        continuous_const).pow 2)
    exact hc.measurable
  · intro σ
    have hw := (Parisi.window A σ i j).property
    exact sq_diff_le_four _ _ (by simpa using hw.1) (by simpa using hw.2)
      q.property.1 q.property.2

end Parisi.GlobalJensen.Proofs

namespace Parisi

public theorem globalJensenWindowTest : Parisi.globalJensenWindowTestStatement :=
  Parisi.GlobalJensen.Proofs.globalJensenWindowTest

end Parisi
