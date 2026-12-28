module
public import Parisi.CavityApproximation.Statements.Rate

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory Parisi Cascade Contracts

private lemma caM_measurable_aux (h : ℝ) (n : ℕ) : Measurable (caM (n := n) h) := by
  unfold caM caAvg caU
  fun_prop

private lemma log_caM_measurable_aux (h : ℝ) (n : ℕ) :
    Measurable (fun y : CaVec n => Real.log (caM h y)) :=
  Real.measurable_log.comp (caM_measurable_aux h n)

private lemma caPick_measurable_aux {n m : ℕ} (r : Fin n → Fin m) :
    Measurable (caPick r : CaVec m → CaVec n) :=
  Measurable.of_eval (fun i => measurable_pi_apply (r i))

public theorem caPrefixValue : Parisi.caPrefixValueStatement := by
  unfold Parisi.caPrefixValueStatement
  intro hVal hPre p C hC P hP m n hn hnm h
  have hv := (hVal p C hC P hP n hn h).2.2.2.2
  rw [hv, ← hPre p C P hP m n hnm]
  congr 1
  rw [integral_map (caPick_measurable_aux (Fin.castLE hnm)).aemeasurable
    (log_caM_measurable_aux h n).aestronglyMeasurable]
  rfl

end Parisi.CavityApproximation.Proofs
