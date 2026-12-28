module
public import Parisi.Quenched.Statements.Replica

public section
open MeasureTheory
namespace Parisi

theorem quenchedRows_of_reindex (slots : QuenchedSlotsStatement)
    (reindex : QuenchedReindexStatement) (factor : QuenchedFubiniStatement) :
    QuenchedRowsStatement := by
  intro X _ G n h hh
  exact factor _ _ (replicas G) (replicas G) n _ (reindex X G n _ (slots n)) h hh

theorem quenchedOnePair_of_map (push : QuenchedMapStatement) :
    QuenchedOnePairStatement := by
  intro rep V _ G A f
  have hw := (rep.2.2.2.1 V A).1
  have hm : Measurable (fun σ => window A σ 0 1) :=
    ((continuous_apply_apply 0 1).comp hw).measurable
  exact ⟨hm, push _ _ (replicas G) _ f hm f.continuous⟩

theorem quenchedFixed_of_rows (rows : QuenchedRowsStatement)
    (one : QuenchedOnePairStatement) : QuenchedFixedStatement := by
  intro rep V _ G k n A j f
  let h := fun (m : Fin n) (τ : ℕ → Spin V) => f m (window (A (j m)) τ 0 1)
  have hp := fun m => one rep V G (A (j m)) (f m)
  have hr := rows _ G n h (fun m => (hp m).2.2.1)

  refine ⟨hr.1, hr.2.trans ?_⟩
  exact Finset.prod_congr rfl fun m _ => (hp m).2.2.2.symm

end Parisi
