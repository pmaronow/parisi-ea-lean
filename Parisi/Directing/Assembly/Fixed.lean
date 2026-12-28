module
public import Parisi.Directing.Statements.Fixed
import Mathlib.Algebra.BigOperators.Fin

public section
open MeasureTheory
namespace Parisi

theorem dirStreamIntegrable_of_pullProduct (hp : DirPullProductStatement) :
    DirStreamIntegrableStatement := by
  intro X _ a ha G n f
  exact (hp (ℕ → X) n f (fun j v => a (v (2*j.val), v (2*j.val+1)))
    (fun _ => ha.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))).2
      (replicas G).toMeasure

theorem dirFixed_of_split (hi : DirStreamIntegrableStatement) (hs : DirSplitStatement)
    (hl : DirSlotLawStatement) : DirFixedStatement := by
  intro hr X _ a ha G n
  induction n with
  | zero =>
    intro f
    simp [dirStream, dirMoment]
  | succ n ih =>
    intro f
    let t : Fin n → C(Signed, ℝ) := fun i => f i.castSucc
    let g := f (Fin.last n)
    have hprod : dirStream a f = fun v => dirStream a t v * dirSlot a n g v := by
      funext v
      exact Fin.prod_univ_castSucc fun i => dirSlot a i.val (f i) v
    have last := hl hr X a ha G n g
    rw [hprod, hs hr X a G n t g (hi X a ha G n t) last.1, ih t, last.2]
    exact (Fin.prod_univ_castSucc fun i => ∫ x, f i x ∂(dirPairLaw a G).toMeasure).symm

end Parisi
