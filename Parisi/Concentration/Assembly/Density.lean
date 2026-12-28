module
public import Parisi.Concentration.Statements.Density
import Mathlib.Analysis.Convex.Deriv

@[expose] public section
namespace Parisi
open Local Set

theorem concCurvature_of_lines (hu : ConcLineDerivStatement) (hq : ConcSquareDerivStatement)
    (hc : ConcChordStatement) : ConcCurvatureStatement := by
  intro I _ U hU hcurv
  apply hc
  intro x w
  have da := hu I U hU x w
  have db := hq I x w
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (f' := fun s => fderiv ℝ U (x + s • w) w - lin (x + s • w) w)
    (f'' := fun s => secondDir U (x + s • w) w - sqNorm w) ?_ ?_ ?_ ?_
  · exact fun t _ => ((da t).1.sub (db t).1).continuousAt.continuousWithinAt
  · exact fun t _ => ((da t).1.sub (db t).1).hasDerivWithinAt
  · exact fun t _ => ((da t).2.sub (db t).2).hasDerivWithinAt
  · intro t _
    exact sub_nonneg.mpr (by simpa only [one_mul] using hcurv (x + t • w) w)

theorem concReindex_of_curvature (hc : ConcCurvatureStatement) (hv : ConcVolumeStatement)
    (hd : ConcDensityStatement) (hn : ConcNormalizeStatement) : ConcReindexStatement := by
  intro I _ n e P hP
  obtain ⟨U, hu, hk, hp⟩ := hP
  obtain ⟨_, hr, _⟩ := hv I (Fin n) e
  obtain ⟨ht, _, hs⟩ := hv (Fin n) I e.symm
  refine ⟨hr.measurable, ht.measurable, U ∘ concChange e.symm,
    hn n _ _ (hu.continuous.comp ht) ?_ (hd I (Fin n) e hr ht.measurable P U hu.continuous hp)⟩
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := (hc I U hu hk).2 (mem_univ (concChange e.symm x))
    (mem_univ (concChange e.symm y)) ha hb hab
  change U (concChange e.symm (a • x + b • y)) - sqNorm (a • x + b • y) / 2 ≤
    a • (U (concChange e.symm x) - sqNorm x / 2) +
    b • (U (concChange e.symm y) - sqNorm y / 2)
  rw [← hs (a • x + b • y), ← hs x, ← hs y]
  exact h

theorem concReindex_of_leaves (hu : ConcLineDerivStatement) (hq : ConcSquareDerivStatement)
    (hc : ConcChordStatement) (hv : ConcVolumeStatement) (hd : ConcDensityStatement)
    (hn : ConcNormalizeStatement) : ConcReindexStatement :=
  concReindex_of_curvature (concCurvature_of_lines hu hq hc) hv hd hn

end Parisi
