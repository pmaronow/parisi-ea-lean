module
public import Parisi.AuxLevel.Statements.Isolation

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial
open MeasureTheory

private theorem slot_vanish {d : Dim} {L : Side} {p : Parameters} {j b : ℕ}
    (hs : alSlots p d L) (hj : j ≤ depth d) (hb : 1 ≤ b) (σ : ALSpin d L) (x : Torus d L) :
    Integrable (fun z : ALInput d L => alResidual p j b σ x z) (iid (Inputs d L)).toMeasure ∧
      (∫ z, alResidual p j b σ x z ∂(iid (Inputs d L)).toMeasure) = 0 := by
  unfold alSlots at hs
  exact hs j hj b hb σ x

private theorem diff_vanish {d : Dim} {L : Side} {p : Parameters} {j k : ℕ}
    (hs : alSlots p d L) (hj : j ≤ depth d) (hk : 1 ≤ k) (σ : ALSpin d L) (x : Torus d L) :
    Integrable (fun z : ALInput d L => alResidual p j k σ x z - alResidual p j (k+1) σ x z)
        (iid (Inputs d L)).toMeasure ∧
      (∫ z, (alResidual p j k σ x z - alResidual p j (k+1) σ x z)
        ∂(iid (Inputs d L)).toMeasure) = 0 := by
  obtain ⟨i1, e1⟩ := slot_vanish (b := k) hs hj hk σ x
  obtain ⟨i2, e2⟩ := slot_vanish (b := k + 1) hs hj (by omega) σ x
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, e1, e2, sub_zero]

public theorem ALZeroBalance : Parisi.ALZeroBalanceStatement := by
  unfold ALZeroBalanceStatement
  intro p d L hs hc
  unfold alCollapsed at hc
  unfold alZeroBalance
  intro k j hv
  have hv' := hv
  unfold alValid at hv
  obtain ⟨hk, hjk⟩ := hv
  rw [Finset.mem_Icc] at hk
  have hk1 : 1 ≤ k := hk.1
  have hkd : k ≤ depth d := hk.2
  have hj : j ≤ depth d := by
    rcases hjk with h | h <;> omega

  have hkey : ∀ z : ALInput d L,
      (∑ σ : ALSpin d L, Real.exp (pathLog p 1 z σ) * alBalance (d := d) (L := L) p k j z σ) =
        ∑ σ : ALSpin d L, ∑ x : Torus d L,
          (alResidual p j k σ x z - alResidual p j (k+1) σ x z) := by
    intro z
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    exact (hc k j hv' σ z).symm
  unfold pathMean
  simp only [hkey]

  have hσ : ∀ σ : ALSpin d L,
      Integrable (fun z : ALInput d L =>
        ∑ x : Torus d L, (alResidual p j k σ x z - alResidual p j (k+1) σ x z))
        (iid (Inputs d L)).toMeasure :=
    fun σ => integrable_finsetSum Finset.univ (fun x _ => (diff_vanish hs hj hk1 σ x).1)
  rw [integral_finsetSum Finset.univ (fun σ _ => hσ σ)]
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  rw [integral_finsetSum Finset.univ (fun x _ => (diff_vanish hs hj hk1 σ x).1)]
  exact Finset.sum_eq_zero (fun x _ => (diff_vanish hs hj hk1 σ x).2)

end Parisi.AuxLevel.Proofs
