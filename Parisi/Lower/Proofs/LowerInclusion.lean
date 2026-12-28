module
public import Parisi.Lower.Statements.Topology
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

namespace Parisi.Lower.Proofs

open Set Topology

private instance lowerInclusionBoxCompact : CompactSpace (Set.Icc (-1 : ℝ) 1) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private theorem lowerInclusion_val (C : Parisi.Local.Radius) (R : Parisi.Arr) (i j : ℕ) :
    (Parisi.Local.enclose C R i j).val = (R i j).val := by
  have hC1 : (1 : ℝ) ≤ C.val := C.property
  have hC0 : (0 : ℝ) ≤ C.val := le_trans zero_le_one hC1
  have hR : (R i j).val ∈ Set.Icc (-1 : ℝ) 1 := (R i j).property
  have hmem : (R i j).val ∈ Set.Icc (-C.val) C.val :=
    ⟨by linarith [hR.1], by linarith [hR.2]⟩
  have hle : -C.val ≤ C.val := by linarith
  simp only [Parisi.Local.enclose, Parisi.Local.clip]
  rw [Set.projIcc_of_mem hle hmem]

private theorem lowerInclusion_continuous (C : Parisi.Local.Radius) :
    Continuous (Parisi.Local.enclose C) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous fun R : Parisi.Arr => (R i j).val :=
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  show Continuous fun R : Parisi.Arr => Parisi.Local.clip C (R i j).val
  exact continuous_projIcc.comp h1

private theorem lowerInclusion_injective (C : Parisi.Local.Radius) :
    Function.Injective (Parisi.Local.enclose C) := by
  intro R S h
  funext i j
  apply Subtype.ext
  calc (R i j).val = (Parisi.Local.enclose C R i j).val := (lowerInclusion_val C R i j).symm
    _ = (Parisi.Local.enclose C S i j).val := by rw [h]
    _ = (S i j).val := lowerInclusion_val C S i j

public theorem LowerInclusion : Parisi.LowerInclusionStatement := by
  unfold Parisi.LowerInclusionStatement
  intro C
  exact ⟨(lowerInclusion_continuous C).isClosedEmbedding (lowerInclusion_injective C),
    fun R i j => lowerInclusion_val C R i j⟩

end Parisi.Lower.Proofs
