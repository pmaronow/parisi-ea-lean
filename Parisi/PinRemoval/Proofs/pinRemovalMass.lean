module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

open Parisi.PinRemoval

private theorem rawMass_nonneg_of_good {U I : Type} [Fintype U] [Fintype I]
    (q : U → ℝ) (D : U → I → ℝ) (x : I → ℝ) (hq : ∀ u, 0 ≤ q u) (u : U) :
    0 ≤ rawMass q D x u :=
  mul_nonneg (hq u) (Real.exp_pos _).le

private theorem rawMass_sum_pos_of_good {U I : Type} [Fintype U] [Fintype I]
    (q : U → ℝ) (D : U → I → ℝ) (x : I → ℝ) (hgood : Good q) :
    0 < ∑ u, rawMass q D x u := by
  obtain ⟨u0, hu0⟩ := hgood.2
  refine Finset.sum_pos' (fun u _ => rawMass_nonneg_of_good q D x hgood.1 u)
    ⟨u0, Finset.mem_univ _, ?_⟩
  exact mul_pos hu0 (Real.exp_pos _)

private theorem lawAt_pm_of_good {U I : Type} [Fintype U] [Fintype I]
    (q : U → ℝ) (D : U → I → ℝ) (x : I → ℝ) (hgood : Good q) :
    PM (lawAt q D x) := by
  have hS : 0 < ∑ u, rawMass q D x u := rawMass_sum_pos_of_good q D x hgood
  unfold PM lawAt normed
  refine ⟨fun u => div_nonneg (rawMass_nonneg_of_good q D x hgood.1 u) hS.le, ?_⟩
  rw [← Finset.sum_div, div_self hS.ne']

public theorem pinRemovalMass : Parisi.pinRemovalMassStatement := by
  intro U I _ _ q D hgood x
  refine ⟨rawMass_sum_pos_of_good q D x hgood, ?_⟩
  exact lawAt_pm_of_good q D x hgood

end Parisi.PinRemoval.Proofs
