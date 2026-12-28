module
public import Parisi.AtVariation.Assembly.Instability
public import Parisi.AtVariation.Statements.Law
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi.AtVariation
open Contracts

theorem selectedVariance_of_law (hLaw : SelectedLawStatement)
    (hRec : FiniteRecursionStatement) (hMin : ParisiMinimumStatement) :
    SelectedVarianceStatement := by
  intro p
  obtain ⟨hPair, hMom⟩ := hLaw hRec hMin p
  exact ⟨hPair, congrArg₂ (fun a b : ℝ => a - b ^ 2) (hMom 2).2.2 (hMom 1).2.2⟩

theorem variation_of_instability (hSelected : SelectedVarianceStatement)
    (hInstability : InstabilityStatement) : AtVariationStatement := by
  intro p hgt
  obtain ⟨hPair, hVariance⟩ := hSelected p
  exact (hInstability p hPair hgt).trans_eq hVariance

theorem package_of_leaves (hIntegral : StabilityIntegralStatement)
    (hAdapter : InstabilityAdapterStatement) (hLaw : SelectedLawStatement) :
    AtVariationPackageStatement := by
  intro hFixed hRec hMin _
  exact variation_of_instability (selectedVariance_of_law hLaw hRec hMin)
    (instability_of_adapter (strictInput_of_fixedPoint hFixed hIntegral) hAdapter)

end Parisi.AtVariation
