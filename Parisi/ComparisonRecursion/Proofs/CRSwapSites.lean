module
public import Parisi.ComparisonRecursion.Statements.Telescope

namespace Parisi.ComparisonRecursion.Proofs

private theorem unitTest_swapTest {d : Dim} {L : Side} (b w : Torus d L)
    (F : Parisi.Spatial.Test d L) (hF : Parisi.Spatial.UnitTest F) :
    Parisi.Spatial.UnitTest (Parisi.Spatial.swapTest b w F) :=
  fun _ => hF _

private theorem atSites_swapTest {d : Dim} {L : Side} (n : ℕ) (Z : Finset (Torus d L))
    (b w : Torus d L) (F : Parisi.Spatial.Test d L) (hw : w ∉ Z)
    (hA : Parisi.Spatial.AtSites n Z F) :
    Parisi.Spatial.AtSites n (insert w (Z.erase b)) (Parisi.Spatial.swapTest b w F) := by
  intro σ τ h
  unfold Parisi.Spatial.swapTest
  apply hA
  intro i hi x hx
  show σ i (Equiv.swap b w x) = τ i (Equiv.swap b w x)
  by_cases hxb : x = b
  · subst hxb
    rw [Equiv.swap_apply_left]
    exact h i hi w (Finset.mem_insert_self w _)
  · by_cases hxw : x = w
    · subst hxw
      exact absurd hx hw
    · rw [Equiv.swap_apply_of_ne_of_ne hxb hxw]
      exact h i hi x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxb, hx⟩))

public theorem CRSwapSites : Parisi.CRSwapSitesStatement := by
  unfold Parisi.CRSwapSitesStatement
  intro d L Z n b w' F hw hF hA
  exact ⟨unitTest_swapTest b w' F hF, atSites_swapTest n Z b w' F hw hA⟩

end Parisi.ComparisonRecursion.Proofs
