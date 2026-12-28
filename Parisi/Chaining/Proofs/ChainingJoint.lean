module
public import Parisi.Chaining.Statements.Gaussian

namespace Parisi.Chaining.Proofs

open MeasureTheory ProbabilityTheory

private lemma vector_eq_sum_columns {J I : Type} [Fintype J] [Fintype I]
    (a : I → J → ℝ) (g : J → ℝ) :
    (fun i => Parisi.Local.lin (a i) g) = ∑ j, g j • (fun i => a i j) := by
  funext i
  simp only [Parisi.Local.lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma test_eq_lin {J I : Type} [Fintype J] [Fintype I]
    (a : I → J → ℝ) (L : (I → ℝ) →L[ℝ] ℝ) (g : J → ℝ) :
    L (fun i => Parisi.Local.lin (a i) g) =
      Parisi.Local.lin (fun j => L (fun i => a i j)) g := by
  rw [vector_eq_sum_columns a g, map_sum]
  simp only [map_smul, smul_eq_mul, Parisi.Local.lin]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

public theorem ChainingJoint : Parisi.ChainingJointStatement := by
  unfold Parisi.ChainingJointStatement
  intro hG J I _ _ a hmeas
  have hX : Measurable (fun (g : J → ℝ) (i : I) => Parisi.Local.lin (a i) g) :=
    Measurable.of_eval hmeas
  refine ⟨hX, ?_⟩
  refine isGaussian_of_map_eq_gaussianReal fun L => ⟨0,
    (Parisi.Local.sqNorm (fun j => L (fun i => a i j))).toNNReal, ?_⟩
  rw [Measure.map_map L.continuous.measurable hX]
  have hfun : (⇑L ∘ fun (g : J → ℝ) (i : I) => Parisi.Local.lin (a i) g) =
      Parisi.Local.lin (fun j => L (fun i => a i j)) :=
    funext fun g => test_eq_lin a L g
  rw [hfun]
  exact (hG.2.2.2.1 J (fun j => L (fun i => a i j)) (fun j => L (fun i => a i j))).1

end Parisi.Chaining.Proofs
