module
public import Parisi.CavityEvaluation.Statements.Sample

@[expose] public section
noncomputable section
open MeasureTheory

namespace Parisi.CavityEvaluation.Proofs

private lemma ceCoord_measurePreserving (n : ℕ) (ν : Law ℝ) (i : Fin n) :
    MeasurePreserving (fun x : Fin n → ℝ => x i) (Parisi.ceProduct n ν) ν.toMeasure :=
  measurePreserving_eval (fun _ : Fin n => ν.toMeasure) i

private lemma ceCoord_integrable (n : ℕ) (ν : Law ℝ) (f : ℝ → ℝ)
    (hf : Integrable f ν.toMeasure) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ => f (x i)) (Parisi.ceProduct n ν) :=
  (ceCoord_measurePreserving n ν i).integrable_comp_of_integrable hf

private lemma ceCoord_integral (n : ℕ) (ν : Law ℝ) (f : ℝ → ℝ)
    (hf : Integrable f ν.toMeasure) (i : Fin n) :
    ∫ x, f (x i) ∂Parisi.ceProduct n ν = ∫ y, f y ∂ν.toMeasure := by
  have hmp := ceCoord_measurePreserving n ν i
  have hm : (Parisi.ceProduct n ν).map (fun x : Fin n → ℝ => x i) = ν.toMeasure :=
    hmp.map_eq
  have hasm : AEStronglyMeasurable f ((Parisi.ceProduct n ν).map (fun x : Fin n → ℝ => x i)) := by
    rw [hm]
    exact hf.aestronglyMeasurable
  calc ∫ x, f (x i) ∂Parisi.ceProduct n ν
      = ∫ y, f y ∂((Parisi.ceProduct n ν).map (fun x : Fin n → ℝ => x i)) :=
        (integral_map hmp.measurable.aemeasurable hasm).symm
    _ = ∫ y, f y ∂ν.toMeasure := by rw [hm]

private lemma ceSum_integrable (n : ℕ) (ν : Law ℝ) (f : ℝ → ℝ)
    (hf : Integrable f ν.toMeasure) :
    Integrable (fun x : Fin n → ℝ => ∑ i, f (x i)) (Parisi.ceProduct n ν) :=
  integrable_finsetSum (Finset.univ) (f := fun i (x : Fin n → ℝ) => f (x i))
    (fun i _ => ceCoord_integrable n ν f hf i)

public theorem ceAverageIntegral : Parisi.ceAverageIntegralStatement := by
  unfold Parisi.ceAverageIntegralStatement
  intro n hn ν f hf
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_, ?_⟩
  · exact (ceSum_integrable n ν f hf).div_const (n : ℝ)
  · show (∫ x, (∑ i, f (x i)) / (n : ℝ) ∂Parisi.ceProduct n ν) = ∫ y, f y ∂ν.toMeasure
    rw [integral_div,
      integral_finsetSum (Finset.univ) (f := fun i (x : Fin n → ℝ) => f (x i))
        (fun i _ => ceCoord_integrable n ν f hf i)]
    simp only [ceCoord_integral n ν f hf]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn']

end Parisi.CavityEvaluation.Proofs
