module
public import Parisi.Guerra.Statements.Pressure
public import Parisi.Guerra.Statements.Trials
public import Parisi.Cascade.Interface

public section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Cascade Contracts

theorem guerraTrialIntegral_of_eval_mean (he : GuerraFieldEvalStatement)
    (hm : GuerraMeanRuleStatement) (hr : FiniteRecursionStatement) :
    GuerraTrialIntegralStatement := by
  intro p V _ _ ν
  have hi := (hr.1 p).2.2 ν
  exact hm p V (fun i h => phi p ν (h i)) (∫ y, phi p ν y ∂gaussianReal 0 p.γ.toNNReal)
    (p.t / 4 * (1 - moment ν 2)) (he p V (phi p ν) hi)

theorem guerraAtomic_of_disintegration_trial (hd : GuerraDisintegrationStatement)
    (ht : GuerraTrialIntegralStatement) (hf : GuerraFiniteStatement) :
    GuerraAtomicStatement := by
  intro p V _ _ _ ν hν
  obtain ⟨_, hi, hleft⟩ := hd p V
  obtain ⟨hj, hright⟩ := ht p V ν
  rw [hleft, ← hright]
  exact integral_mono hi hj (fun h => hf p V h ν hν)

theorem guerra_of_atomic_continuity (h : GuerraAtomicStatement)
    (hr : FiniteRecursionStatement) (ha : AtomicApproximationStatement) : GuerraStatement := by
  intro p V _ _ _ ν
  exact ha.1.induction (P := fun μ => pressure p (skK V) ≤ functional p μ)
    (h p V) (isClosed_le continuous_const (hr.2 p).1) ν

end Parisi
