module
public import Parisi.Packages.Interface
public import Parisi.UniformLimits.Assembly.Selection
public import Parisi.UniformLimits.Assembly.BoundedSides

public section
open Filter
namespace Parisi
open Contracts

theorem uniformLimitsPackage_of_criteria
    (selection : uniformLimitsSelectionStatement)
    (sides : uniformLimitsSidesStatement)
    (supremum : uniformLimitsSupremumStatement) : UniformLimitsPackageStatement := by
  intro hs
  have hthree : ∀ a : ℝ, 0 < a → ∀ᶠ d in atTop, 3 ≤ scale d a :=
    fun a ha => (hs.2 a ha).2.2.1.mono fun _ hd => hd.1
  exact ⟨selection, fun r a b ha => sides r a b (hthree a ha),
    fun r a b ha => supremum r a b (hthree a ha)⟩

theorem uniformLimitsPackage_of_leaves
    (detect : uniformLimitsDetectionStatement)
    (along : uniformLimitsAlongStatement)
    (sequences : uniformLimitsSideSequencesStatement)
    (finiteImage : uniformLimitsFiniteImageStatement)
    (supBound : uniformLimitsSupBoundStatement) : UniformLimitsPackageStatement := by
  have selection := uniformLimitsSelection_of_along_failure along
    (uniformLimitsFailure_of_detection detect)
  exact uniformLimitsPackage_of_criteria selection
    (uniformLimitsSides_of_selection_sideSequences selection sequences)
    (uniformLimitsSupremum_of_finiteImage_supBound finiteImage supBound)

end Parisi
