module
public import Parisi.CavityApproximation.Statements.Selection

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private lemma caAct_neg_apply {m n : ℕ} (B : Fin n → CaVec m) (z : CaVec m) :
    (fun y : CaVec n => -y) (caAct B z) = caAct (fun i j => -B i j) z := by
  funext i
  simp only [caAct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma measurable_caAct {m n : ℕ} (B : Fin n → CaVec m) : Measurable (caAct B) := by
  refine Measurable.of_eval fun i => ?_
  show Measurable fun z : CaVec m => ∑ j, B i j * z j
  exact Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (measurable_pi_apply j)

private lemma caRows_neg {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → CaVec m}
    (h : caRows A B) : caRows A (fun i j => -B i j) := by
  intro i k
  simp only [neg_mul_neg]
  exact h i k

public theorem caFixedNeg : Parisi.caFixedNegStatement := by
  unfold Parisi.caFixedNegStatement
  intro hReal hFact p C n R hGram
  obtain ⟨B, hB⟩ := hFact p C n
  have hRows : caRows (caCov p n R) (B R) := hB.2 R hGram
  have h1 := hReal p C n n R (B R) hRows
  have h2 := hReal p C n n R (fun i j => -B R i j) (caRows_neg hRows)
  conv_lhs => rw [← h1]
  conv_rhs => rw [← h2]
  rw [Measure.map_map measurable_neg (measurable_caAct _)]
  congr 1
  funext z
  exact caAct_neg_apply (B R) z

end Parisi.CavityApproximation.Proofs
