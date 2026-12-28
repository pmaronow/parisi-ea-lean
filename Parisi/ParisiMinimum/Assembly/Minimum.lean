module
public import Parisi.ParisiMinimum.Statements.Minimum
public import Parisi.ParisiMinimum.Assembly.Pair
import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridLipschitz

public section
namespace Parisi.ParisiMinimum
open Contracts

theorem gridConstruction_of_extension (hg : GridExtensionStatement) :
    GridConstructionStatement :=
  fun hr p => SpinGlass.scalarGridConstruction_of_extension (hg hr p)

theorem gridResults_of_construction (hc : GridConstructionStatement) :
    GridResultsStatement :=
  fun hr p => SpinGlass.ScalarGridConstruction.toResults (hc hr p)

theorem publicPairExists_of_grid (hg : GridResultsStatement) (hp : PairFromGridStatement)
    (hf : FunctionalUniqueStatement) : PublicPairExistsStatement := by
  intro hr p
  obtain ⟨F, μ, hpair⟩ := hp p (hg hr p)
  have he := (hf hr p F).mp ((hpair.1 F).mpr rfl)
  exact ⟨μ, he ▸ hpair⟩

theorem uniqueMinimum_of_pair (hp : PublicPairExistsStatement)
    (hm : MinimizerEquivStatement) : UniqueMinimumStatement := by
  intro hr p
  obtain ⟨μ, hpair⟩ := hp hr p
  exact ⟨μ, (hm p μ).mp ((hpair.2 μ).mpr rfl),
    fun ν hν => (hpair.2 ν).mp ((hm p ν).mpr hν)⟩

theorem minimizer_of_unique (hu : UniqueMinimumStatement) (hr : FiniteRecursionStatement) :
    Targets.minimizer_uniqueStatement := by
  intro p
  have h := hu hr p
  have hmin : Minimizes p (parisiMeasure p) := by
    unfold parisiMeasure
    exact Classical.epsilon_spec h.exists
  exact ⟨hmin, fun _ hν => h.unique hν hmin⟩

theorem uniqueMinimum_of_adapters (hg : GridExtensionStatement) (hs : ScaleStatement)
    (hp : PairFromGridStatement) : UniqueMinimumStatement :=
  uniqueMinimum_of_pair
    (publicPairExists_of_grid (gridResults_of_construction (gridConstruction_of_extension hg))
      hp (functionalUnique_of_leaves hg hs))
    minimizerEquiv_of_definitions

end Parisi.ParisiMinimum
