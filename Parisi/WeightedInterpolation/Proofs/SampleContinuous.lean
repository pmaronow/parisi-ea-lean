module
public import Parisi.WeightedInterpolation.Statements.Product

namespace Parisi.WeightedInterpolation.Proofs

open Parisi.WeightedInterpolation

private theorem exists_pos_weight {I : Type} [Fintype I] {w : I → ℝ} (hw : Weights w) :
    ∃ i, 0 < w i := by
  by_contra h
  have hle : ∀ i, w i ≤ 0 := fun i => not_lt.mp fun hi => h ⟨i, hi⟩
  have hz : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hle i) (hw.1 i)
  have hpos : 0 < ∑ i, w i := hw.2
  linarith

private theorem denom_pos {I : Type} [Fintype I] {w : I → ℝ} (hw : Weights w) (x : I → ℝ) :
    0 < denom w x := by
  obtain ⟨i, hi⟩ := exists_pos_weight hw
  unfold denom
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw.1 j) (Real.exp_pos _).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (Real.exp_pos _)⟩

private theorem denom_cont {I : Type} [Fintype I] (w : I → ℝ) : Continuous (denom w) := by
  unfold denom
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_apply i))

private theorem logZ_cont {I : Type} [Fintype I] {w : I → ℝ} (hw : Weights w) :
    Continuous (logZ w) := by
  unfold logZ
  exact (denom_cont w).log fun x => (denom_pos hw x).ne'

private theorem mass_cont {I : Type} [Fintype I] {w : I → ℝ} (hw : Weights w) :
    Continuous (mass w) := by
  refine continuous_pi fun i => ?_
  unfold mass
  exact Continuous.div (by fun_prop) (denom_cont w) fun x => (denom_pos hw x).ne'

private theorem cont_avg {X I : Type} [TopologicalSpace X] [Fintype I]
    {r v : X → I → ℝ} (hr : ∀ i, Continuous fun x => r x i)
    (hv : ∀ i, Continuous fun x => v x i) : Continuous fun x => avg (r x) (v x) := by
  unfold avg
  exact continuous_finsetSum _ fun i _ => (hr i).mul (hv i)

private theorem cont_cost {X I : Type} [TopologicalSpace X] [Fintype I]
    {r : X → I → ℝ} (hr : ∀ i, Continuous fun x => r x i) (M : Matrix I I ℝ) :
    Continuous fun x => cost (r x) M := by
  unfold cost row
  refine continuous_finsetSum _ fun i _ => (hr i).mul ?_
  exact continuous_const.sub (continuous_finsetSum _ fun j _ => (hr j).mul continuous_const)

private theorem field_cont {I : Type} {m : ℕ} (U : Factor I m) (i : I) :
    Continuous fun g : Draw m => field U g i := by
  unfold field Parisi.Local.lin
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private theorem field_fst_cont {I : Type} {m : ℕ} (U : Factor I m) (i : I) :
    Continuous fun z : Inputs m => field U z.1 i :=
  (field_cont U i).comp continuous_fst

private theorem field_snd_cont {I : Type} {m : ℕ} (U : Factor I m) (i : I) :
    Continuous fun z : Inputs m => field U z.2 i :=
  (field_cont U i).comp continuous_snd

private theorem mix_cont {I : Type} {m : ℕ} (U V : Factor I m) (s t : ℝ) :
    Continuous fun z : Inputs m => mix U V s t z := by
  refine continuous_pi fun i => ?_
  unfold mix
  exact (continuous_const.mul (field_fst_cont U i)).add
    (continuous_const.mul (field_snd_cont V i))

private theorem mix_cont_of {X I : Type} [TopologicalSpace X] {m : ℕ}
    {σ τ : X → ℝ} (hσ : Continuous σ) (hτ : Continuous τ)
    (U V : Factor I m) (z : Inputs m) :
    Continuous fun x => mix U V (σ x) (τ x) z := by
  refine continuous_pi fun i => ?_
  unfold mix
  exact (hσ.mul continuous_const).add (hτ.mul continuous_const)

private theorem sqrt_one_sub_cont : Continuous fun u : ℝ => Real.sqrt (1 - u) :=
  Real.continuous_sqrt.comp (continuous_const.sub continuous_id)

private theorem sample_u_cont {I : Type} [Fintype I] {m : ℕ} {w : I → ℝ} (hw : Weights w)
    (U V : Factor I m) (z : Inputs m) :
    Continuous fun u : ℝ => sample w U V (Real.sqrt u) (Real.sqrt (1 - u)) z :=
  (logZ_cont hw).comp (mix_cont_of Real.continuous_sqrt sqrt_one_sub_cont U V z)

public theorem SampleContinuous : Parisi.WeightedInterpolation.SampleContinuousStatement := by
  unfold Parisi.WeightedInterpolation.SampleContinuousStatement
  intro I _ w hw m U V s t
  have hmass : ∀ j : I, Continuous fun z : Inputs m => mass w (mix U V s t z) j :=
    fun j => (continuous_apply j).comp ((mass_cont hw).comp (mix_cont U V s t))
  have hfst : ∀ j : I, Continuous fun z : Inputs m => field U z.1 j :=
    fun j => field_fst_cont U j
  have hsnd : ∀ j : I, Continuous fun z : Inputs m => field V z.2 j :=
    fun j => field_snd_cont V j
  refine ⟨(logZ_cont hw).comp (mix_cont U V s t), ?_, ?_, ?_, ?_⟩
  · unfold leftAvg
    exact cont_avg hmass hfst
  · unfold rightAvg
    exact cont_avg hmass hsnd
  · intro M
    unfold contracted
    exact cont_cost hmass M
  · intro z
    exact sample_u_cont hw U V z

end Parisi.WeightedInterpolation.Proofs
