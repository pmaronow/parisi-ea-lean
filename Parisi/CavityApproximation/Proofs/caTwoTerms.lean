module
public import Parisi.CavityApproximation.Statements.FiniteDerivative

namespace Parisi.CavityApproximation.Proofs

private lemma two_cosh_add_eq (h x : ℝ) :
    2 * Real.cosh (h + x) = Real.exp h * Real.exp x + Real.exp (-h) * Real.exp (-x) := by
  have h1 : Real.exp (h + x) = Real.exp h * Real.exp x := Real.exp_add h x
  have h2 : Real.exp (-(h + x)) = Real.exp (-h) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.cosh_eq, h1, h2]
  ring

private lemma sum_two_cosh_eq {n : ℕ} (h : ℝ) (y : Parisi.CaVec n) :
    ∑ i, 2 * Real.cosh (h + y i) =
      Real.exp h * ∑ i, Real.exp (y i) + Real.exp (-h) * ∑ i, Real.exp (-y i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => two_cosh_add_eq h (y i))

private lemma caPlus_pos_aux {n : ℕ} (hn : 0 < n) (y : Parisi.CaVec n) :
    0 < Parisi.caPlus y := by
  unfold Parisi.caPlus Parisi.caAvg
  have hsum : 0 < ∑ i, Real.exp (y i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos (y i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact div_pos hsum (Nat.cast_pos.mpr hn)

private lemma caMinus_pos_aux {n : ℕ} (hn : 0 < n) (y : Parisi.CaVec n) :
    0 < Parisi.caMinus y := by
  unfold Parisi.caMinus Parisi.caAvg
  have hsum : 0 < ∑ i, Real.exp (-y i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos (-y i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact div_pos hsum (Nat.cast_pos.mpr hn)

public theorem caTwoTerms : Parisi.caTwoTermsStatement := by
  intro n hn y
  refine ⟨caPlus_pos_aux hn y, caMinus_pos_aux hn y, ?_⟩
  funext h
  unfold Parisi.caF Parisi.caTilt
  congr 1
  unfold Parisi.caPlus Parisi.caMinus Parisi.caAvg
  rw [sum_two_cosh_eq h y]
  ring

end Parisi.CavityApproximation.Proofs
