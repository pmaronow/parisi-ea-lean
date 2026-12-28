module
public import Parisi.FiniteRecursion.Statements.Mark

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Parisi.Cascade

private theorem linearRec_shift
    (hcons : ∀ (r : ℕ) (d : Fin (r+1) → ℝ) (y : ℝ) (z : Fin r → ℝ),
      linear d (Fin.cons y z) = Real.sqrt (d 0) * y + linear (Fin.tail d) z)
    (hstep : ∀ (m v x : ℝ), 0 < m → 0 ≤ v → Parisi.smooth m v id x = x + m * v / 2) :
    ∀ (r : ℕ) (m d : Fin r → ℝ), (∀ i, 0 < m i) → (∀ i, 0 ≤ d i) → ∀ x : ℝ,
      markRec r m (normals r) (fun y => x + linear d y) = x + drift m d := by
  intro r
  induction r with
  | zero =>
    intro m d _ _ x
    simp [markRec, linear, drift]
  | succ n ih =>
    intro m d hm hd x

    have key : ∀ y : ℝ,
        markRec n (Fin.tail m) (normals n) (fun z => x + linear d (Fin.cons y z))
          = (x + Real.sqrt (d 0) * y) + drift (Fin.tail m) (Fin.tail d) := by
      intro y
      have h1 : (fun z : Fin n → ℝ => x + linear d (Fin.cons y z))
          = (fun z => (x + Real.sqrt (d 0) * y) + linear (Fin.tail d) z) := by
        funext z
        rw [hcons n d y z]
        ring
      rw [h1]
      exact ih (Fin.tail m) (Fin.tail d) (fun i => hm i.succ) (fun i => hd i.succ) _

    have hrec : markRec (n+1) m (normals (n+1)) (fun y => x + linear d y)
        = Real.log (∫ y, Real.exp (m 0 * markRec n (Fin.tail m) (normals n)
            (fun z => x + linear d (Fin.cons y z))) ∂normal.toMeasure) / m 0 := rfl
    have hne : m 0 ≠ 0 := (hm 0).ne'
    have hstd : Parisi.standard = normal.toMeasure := rfl

    have hint : (∫ y, Real.exp (m 0 * markRec n (Fin.tail m) (normals n)
            (fun z => x + linear d (Fin.cons y z))) ∂normal.toMeasure)
        = ∫ z, Real.exp (m 0 * ((x + drift (Fin.tail m) (Fin.tail d))
            + Real.sqrt (d 0) * z)) ∂Parisi.standard := by
      rw [hstd]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [key]
      congr 1
      ring
    have hsm' : Parisi.smooth (m 0) (d 0) id (x + drift (Fin.tail m) (Fin.tail d))
        = Real.log (∫ z, Real.exp (m 0 * ((x + drift (Fin.tail m) (Fin.tail d))
            + Real.sqrt (d 0) * z)) ∂Parisi.standard) / m 0 := by
      simp [Parisi.smooth, hne]
    have hsm : Parisi.smooth (m 0) (d 0) id (x + drift (Fin.tail m) (Fin.tail d))
        = (x + drift (Fin.tail m) (Fin.tail d)) + m 0 * d 0 / 2 :=
      hstep (m 0) (d 0) _ (hm 0) (hd 0)
    have hdrift : drift m d = drift (Fin.tail m) (Fin.tail d) + m 0 * d 0 / 2 := by
      unfold drift
      rw [Fin.sum_univ_succ]
      simp only [Fin.tail]
      ring
    rw [hrec, hint, ← hsm', hsm, hdrift]
    ring

public theorem LinearRec : Parisi.FiniteRecursion.LinearRecStatement := by
  unfold Parisi.FiniteRecursion.LinearRecStatement
  intro hcons hnm hstep r m d hvalid hd
  have hpos : ∀ i, 0 < m i := fun i => (hvalid.2 i).1
  have hfun : tilt d 1 = fun y => 0 + linear d y := by
    funext y
    simp [tilt]
  rw [hfun, linearRec_shift hcons (fun m v x hm hv => hstep hnm m v x hm hv) r m d hpos hd 0,
    zero_add]

end Parisi.FiniteRecursion.Proofs
