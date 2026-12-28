module
public import Parisi.FiniteRecursion.Statements.Mark

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory ProbabilityTheory

private lemma offer_cons {r : ℕ} (d : Fin (r+1) → ℝ) (u y : ℝ)
    (hC : ConsLinearStatement) :
    (fun z : Fin r → ℝ => Parisi.FiniteRecursion.offer d u (Fin.cons y z)) =
      Parisi.FiniteRecursion.offer (Fin.tail d) (u + Real.sqrt (d 0) * y) := by
  have hL : ∀ z : Fin r → ℝ,
      Parisi.FiniteRecursion.linear d (Fin.cons y z) =
        Real.sqrt (d 0) * y + Parisi.FiniteRecursion.linear (Fin.tail d) z :=
    fun z => hC r d y z
  funext z
  unfold Parisi.FiniteRecursion.offer
  rw [hL z, ← add_assoc]

private lemma recursion_succ {r : ℕ} (m d : Fin (r+1) → ℝ) (u : ℝ)
    (hC : ConsLinearStatement) :
    Parisi.FiniteRecursion.recursion m d u =
      Real.log (∫ y, Real.exp (m 0 *
        Parisi.FiniteRecursion.recursion (Fin.tail m) (Fin.tail d)
          (u + Real.sqrt (d 0) * y))
          ∂(Parisi.FiniteRecursion.normal.toMeasure)) / m 0 := by
  have hinner : ∀ y : ℝ,
      Parisi.Cascade.markRec r (Fin.tail m) (Parisi.FiniteRecursion.normals r)
          (fun z => Parisi.FiniteRecursion.offer d u (Fin.cons y z)) =
        Parisi.FiniteRecursion.recursion (Fin.tail m) (Fin.tail d)
          (u + Real.sqrt (d 0) * y) := by
    intro y
    rw [offer_cons d u y hC]
    rfl
  show Real.log (∫ y, Real.exp (m 0 *
      Parisi.Cascade.markRec r (Fin.tail m) (Parisi.FiniteRecursion.normals r)
        (fun z => Parisi.FiniteRecursion.offer d u (Fin.cons y z)))
      ∂(Parisi.FiniteRecursion.normal.toMeasure)) / m 0 = _
  simp only [hinner]

public theorem CoshStep : Parisi.FiniteRecursion.CoshStepStatement := by
  unfold Parisi.FiniteRecursion.CoshStepStatement
  intro hC r m d hm
  funext u
  rw [recursion_succ m d u hC]
  unfold Parisi.smooth
  simp only [hm, ↓reduceIte]
  rfl

end Parisi.FiniteRecursion.Proofs
