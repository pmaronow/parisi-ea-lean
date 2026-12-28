module
public import Parisi.PeriodicCompactness.Statements.Coordinates

public section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Contracts

theorem pcProductLaw_of_coordinates (hIndex : pcIndexStatement)
    (hVar : pcBondVarStatement) (hScale : pcScaleLawStatement)
    (hGroup : pcGroupLawStatement) : pcProductLawStatement := by
  intro p d V inst s K h
  obtain ⟨hinj, hfun⟩ := hIndex p d V s K h
  rw [show pcRead p s = _ from funext hfun]
  apply hGroup p d V _ (pcVar p K) (pcIndex h) hinj
  intro x j
  cases j with
  | none => exact Measure.map_id
  | some i =>
    rw [hVar p d V s K h x i]
    exact hScale p d

theorem pcLatticeLaw_of_directions (h : pcLatticeDirectionsStatement)
    (hLaw : pcProductLawStatement) : pcLatticeLawStatement :=
  fun p d => hLaw p d _ _ _ (h d)

theorem pcTorusLaw_of_directions (hGeom : GeometryStatement)
    (h : pcTorusDirectionsStatement) (hSide : pcSideKernelStatement)
    (hLaw : pcProductLawStatement) : pcTorusLawStatement := by
  intro p d n
  rw [hSide d n]
  exact hLaw p d _ _ _ (h hGeom d (pcSide n))

end Parisi
