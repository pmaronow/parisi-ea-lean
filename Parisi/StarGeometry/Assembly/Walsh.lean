module
public import Parisi.StarGeometry.Statements.Walsh

public section
open scoped Classical
namespace Parisi
open Spatial

theorem sgWalshKernel_of_parts (ext : sgExtendStatement) (slice : sgSliceStatement)
    (tensor : sgTensorStatement) (delta : sgDeltaStatement) : sgWalshKernelStatement := by
  intro d L m W x σ
  rw [tensor]
  refine (Finset.prod_congr rfl (fun j _ => slice d L W (sgExtend m W x j.val) (σ j.val))).trans ?_
  rw [delta, (ext d L m W).1]

theorem sgWalshExpansion_of_parts (ext : sgExtendStatement) (counts : sgCountsStatement)
    (tests : sgWalshTestStatement) (kernel : sgWalshKernelStatement)
    (invert : sgInversionStatement) (bound : sgHatBoundStatement) : sgWalshExpansionStatement := by
  intro d L m W F hu hs
  obtain ⟨slots, recover⟩ := (ext d L m W).2 F hs
  obtain ⟨cube, masks⟩ := counts d L m W
  refine ⟨slots, fun T _ => (tests d L m T).1,
    fun σ => invert d L m W F σ (recover σ) (fun x => kernel d L m W x σ), ?_⟩
  calc
    _ ≤ ∑ _T ∈ sgMasks m W, (1:ℝ) :=
      Finset.sum_le_sum fun T _ => bound d L m W F T hu cube (tests d L m T).2
    _ = _ := by simp [masks]

theorem sgMaskRate_of_parts (charge : sgChargeStatement) (mono : sgRateMonoStatement) :
    sgMaskRateStatement := by
  intro p C d L m n B W S hC fp blocks transfer T hT
  obtain ⟨sub, cost⟩ := charge d L m W T hT
  rw [fp.1] at cost
  have size := fp.2.2.2.2.2.2.2
  have h := transfer m S T ∅ (blocks T sub) (by simp)
  have hD : 0 ≤ Real.log d.val := Real.log_nonneg (Nat.one_le_cast.mpr d.property)
  refine le_trans ?_ (mono C (Real.log d.val) B.card _ (starBudget m n) (m*n:ℕ)
    hC hD (Nat.cast_nonneg _) (Nat.cast_le.mpr size) cost)
  simp only [character, Finset.prod_empty, one_mul] at h
  exact h

theorem sgReferenceRaw_of_parts (walsh : sgWalshExpansionStatement)
    (mask : sgMaskRateStatement) (sum : sgSumStatement) : sgReferenceRawStatement := by
  intro rep p C d L m n B W S hC fp blocks transfer F hu hs
  obtain ⟨first, slots, expansion, mass⟩ := walsh d L m W F hu hs
  rw [fp.1] at mass
  exact sum rep p d L B m m F _ (sgMasks m W) (sgHat W F) sgWalsh ((2:ℝ)^(m*n))
    (sgRate C (Real.log d.val) (starBudget m n) (m*n:ℕ)) first slots
    (fun σ _ => expansion σ) mass (Real.exp_pos _).le
    (mask p C d L m n B W S hC fp blocks transfer)

end Parisi
