module
public import Parisi.ParisiConvexity.Statements.Potential
import Mathlib.Tactic.Ring

public section
namespace Parisi.ParisiConvexity

theorem publicMixStrict_of_allFields (hmix : MixtureStatement) (hstrict : AllFieldsStatement) :
    PublicMixStrictStatement := by
  intro p μ ν hne θ hθ h
  rw [hmix μ ν θ]
  exact hstrict p μ ν hne θ hθ h

theorem shiftedStrict_of_publicMixStrict (hstrict : PublicMixStrictStatement) :
    ShiftedStrictStatement := by
  intro p μ ν hne θ hθ h
  unfold shiftedPotential
  exact (add_lt_add_of_le_of_lt (le_refl (Real.log 2))
    (hstrict p μ ν hne θ hθ h)).trans_eq (by ring)

theorem potentialData_of_adapters (hext : PotentialExtensionStatement)
    (hmix : MixtureStatement) (hstrict : AllFieldsStatement) : PotentialDataStatement :=
  ⟨hext, shiftedStrict_of_publicMixStrict (publicMixStrict_of_allFields hmix hstrict)⟩

end Parisi.ParisiConvexity
