module
public import Parisi.ParisiMinimum.Statements.Pair
import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridPenalty

public section
namespace Parisi.ParisiMinimum

theorem averagedIdentity_of_scale (hg : GridExtensionStatement) (hs : ScaleStatement) :
    AveragedIdentityStatement := by
  intro hrec p
  funext ν
  unfold functional SpinGlass.averagedScalarFunctional
  exact congrArg (fun x => x - p.t / 4 * (1 - moment ν 2))
    (hs p (hg hrec p) ν ((hrec.1 p).2.2 ν)).2

theorem functional_of_averaged (hg : GridExtensionStatement) (ha : AveragedIdentityStatement) :
    FunctionalStatement := by
  intro hrec p
  refine ⟨(hrec.2 p).1, ?_⟩
  intro ν L ht
  exact (congrFun (ha hrec p) ν).trans
    (SpinGlass.gridFunctional_eq_averagedScalarFunctional (hg hrec p) p.γ ν L ht).symm

theorem functionalUnique_of_grid (hf : FunctionalStatement) : FunctionalUniqueStatement := by
  intro hrec p F
  refine ⟨fun h => SpinGlass.parisiFunctional_unique_of_grid h (hf hrec p), ?_⟩
  rintro rfl
  exact hf hrec p

theorem minimizerEquiv_of_definitions : MinimizerEquivStatement :=
  fun _ _ => Iff.rfl

theorem selectedEquality_of_unique (hf : FunctionalUniqueStatement)
    (hm : MinimizerEquivStatement) : SelectedEqualityStatement := by
  intro hrec hmin p F μ
  constructor
  · intro hpair
    have he := (hf hrec p F).mp ((hpair.1 F).mpr rfl)
    subst F
    exact ⟨rfl, (hmin.1 p).2 μ ((hm p μ).mp ((hpair.2 μ).mpr rfl))⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨hf hrec p, fun ν => (hm p ν).trans ?_⟩
    exact ⟨(hmin.1 p).2 ν, fun e => e.symm ▸ (hmin.1 p).1⟩

theorem selectedPair_of_equality (he : SelectedEqualityStatement) : SelectedPairStatement :=
  fun hrec hmin p => (he hrec hmin p _ _).mpr ⟨rfl, rfl⟩

theorem functionalUnique_of_leaves (hg : GridExtensionStatement) (hs : ScaleStatement) :
    FunctionalUniqueStatement :=
  functionalUnique_of_grid (functional_of_averaged hg (averagedIdentity_of_scale hg hs))

theorem selectedPair_of_leaves (hg : GridExtensionStatement) (hs : ScaleStatement) :
    SelectedPairStatement :=
  selectedPair_of_equality (selectedEquality_of_unique
    (functionalUnique_of_leaves hg hs) minimizerEquiv_of_definitions)

end Parisi.ParisiMinimum
