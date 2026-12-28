module
public import Parisi.ParisiConvexity.Statements.Bridge
public import Parisi.ParisiConvexity.Assembly.Potential
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts ParisiConvexity

theorem ParisiConvexity.phiValue_of_extension (hunique : PhiUniqueStatement)
    (hext : PotentialExtensionStatement) : PhiValueStatement :=
  fun hrec p => hunique hrec p (shiftedPotential p) (hext p)

theorem ParisiConvexity.strict_of_phiValue (hvalue : PhiValueStatement)
    (hstrict : ShiftedStrictStatement) (hrec : FiniteRecursionStatement) :
    ParisiConvexityStatement := by
  intro p μ ν hne θ hθ h
  rw [hvalue hrec p]
  exact hstrict p μ ν hne θ hθ h

theorem parisiConvexityPackage_of_leaves
    (hext : PotentialExtensionStatement)
    (hmix : MixtureStatement)
    (hstrict : AllFieldsStatement)
    (hunique : PhiUniqueStatement) : ParisiConvexityPackageStatement := by
  intro hrec _ _ _
  obtain ⟨hgrid, hshift⟩ := potentialData_of_adapters hext hmix hstrict
  exact strict_of_phiValue (phiValue_of_extension hunique hgrid) hshift hrec

end Parisi
