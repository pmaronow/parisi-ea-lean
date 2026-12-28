module
public import Parisi.FiniteRecursion.Statements.Blocks

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory
open Parisi.Cascade

public theorem PairTest : Parisi.FiniteRecursion.PairTestStatement := by
  intro hObs hPairs p r n q s hs D

  have hf : Measurable (fun u : Labels r n × (Fin n → ℝ) =>
      observation p q D.1 D.2.2 u.1 u.2) := by
    have h := (hObs p r q).2 n
    have hg : Measurable (fun u : Labels r n × (Fin n → ℝ) =>
        ((D.1, D.2.2, u.1, u.2) : ℝ × Marks r ℝ × Labels r n × (Fin n → ℝ))) :=
      measurable_const.prodMk (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd))
    exact h.comp hg

  rw [← hPairs hObs p r n q D, Measure.map_apply hf hs,
    Measure.prod_apply (hf hs)]
  rfl
