module
public import Parisi.CascadeMarking.Statements.Prefix

namespace Parisi.CascadeMarking.Proofs

open MeasureTheory Parisi.Cascade OAI.IsingPerceptron

private theorem readRec_aux (r : ℕ) (T S : Type) [MeasurableSpace T]
    (b : ℕ → ℝ) (μ : ℕ → Law T) (u : ℕ → S × T → S) (F : S → ℝ) (s : S) :
    cascadeRecursion r b μ u F s =
      markRec r (cut r b) (cut r μ) (fun y => F (sweep r u s y)) := by
  induction r generalizing b μ u s with
  | zero => rfl
  | succ n ih =>
    have hint : ∀ a : T,
        cascadeRecursion n (fun j => b (j+1)) (fun j => μ (j+1)) (fun j => u (j+1)) F (u 0 (s, a))
          = markRec n (cut n (fun j => b (j+1))) (cut n (fun j => μ (j+1)))
              (fun z => F (sweep (n+1) u s (Fin.cons a z))) := by
      intro a
      exact ih _ _ _ _
    have hcongr :
        (∫ a, Real.exp (b 0 * cascadeRecursion n (fun j => b (j+1)) (fun j => μ (j+1))
            (fun j => u (j+1)) F (u 0 (s, a))) ∂(μ 0 : Measure T))
          = ∫ a, Real.exp (b 0 * markRec n (cut n (fun j => b (j+1)))
              (cut n (fun j => μ (j+1))) (fun z => F (sweep (n+1) u s (Fin.cons a z))))
              ∂(μ 0 : Measure T) := by
      simp only [hint]
    show Real.log (∫ a, Real.exp (b 0 * cascadeRecursion n (fun j => b (j+1))
        (fun j => μ (j+1)) (fun j => u (j+1)) F (u 0 (s, a))) ∂(μ 0 : Measure T)) / b 0
        = markRec (n+1) (cut (n+1) b) (cut (n+1) μ) (fun y => F (sweep (n+1) u s y))
    rw [hcongr]
    rfl

public theorem ReadRec : Parisi.CascadeMarking.ReadRecStatement := by
  intro r T S _ b μ u F s
  exact readRec_aux r T S b μ u F s

end Parisi.CascadeMarking.Proofs
