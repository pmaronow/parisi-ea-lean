module
public import Parisi.ProfileLimit.Statements.Uniform

namespace Parisi.ProfileLimit.Proofs

open MeasureTheory

private theorem zeroBlock_const (F : C(Parisi.Block 1 0, ℝ)) (x : Parisi.Block 1 0) :
    F x = F (fun i => Fin.elim0 i) := by
  rw [Subsingleton.elim x (fun i => Fin.elim0 i)]

private theorem integral_const_prob {X : Type} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (c : ℝ) : ∫ _, c ∂μ.toMeasure = c := by
  simp

private theorem average_const {V : Type} (P : Parisi.Ensemble V) (c : ℝ) :
    Parisi.average P (fun _ => c) = c := by
  unfold Parisi.average
  simp only [integral_const_prob]

public theorem plimZeroBlock : Parisi.plimZeroBlockStatement := by
  intro V P A Q F
  have hL : ∀ σ : ℕ → Parisi.Spin V,
      F (Parisi.block 0 (Parisi.window A σ)) = F (fun i => Fin.elim0 i) :=
    fun σ => zeroBlock_const F _
  have hR : ∀ R : Parisi.Arr,
      F (Parisi.block 0 R) = F (fun i => Fin.elim0 i) :=
    fun R => zeroBlock_const F _
  unfold Parisi.Local.lawTest
  simp only [hL, hR]
  rw [average_const, integral_const_prob]

end Parisi.ProfileLimit.Proofs
