module
public import Parisi.FiniteRecursion.Statements.Blocks

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory ProbabilityTheory Set
open Parisi Parisi.Cascade

private noncomputable def leadBlock {r n : ℕ} (q : Grid r) (a : Labels r n) :
    Parisi.Block 1 n :=
  fun i j => if i.val = j.val then signed 1 else signed (depthValue q (a i) (a j))

private noncomputable def leadKernel (p : Parameters) (n : ℕ) (B : Parisi.Block 1 n) :
    Measure (Fin n → ℝ) :=
  (multivariateGaussian 0 (Matrix.of fun i j : Fin n => p.t * (B i j).val)).map (fun y i => y i)

private noncomputable def leadCore (p : Parameters) (n : ℕ) {r : ℕ} (q : Grid r)
    (B : Parisi.Block 1 n) : Measure (Fin n → ℝ) := by
  classical
  exact if B ∈ Set.range (leadBlock (n := n) q) then leadKernel p n B else 0

private theorem leadBlock_eq {r n : ℕ} (q : Grid r) (α : ℕ → Branches r) :
    Parisi.block n (leafArray q α) = leadBlock (n := n) q (leading n α) := by
  funext i j
  rfl

private theorem leadCore_measurable (p : Parameters) (n : ℕ) {r : ℕ} (q : Grid r) :
    Measurable (leadCore p n q) := by
  refine measurable_of_measurable_on_compl_countable (Set.range (leadBlock (n := n) q))
    (Set.countable_range (leadBlock (n := n) q)) ?_
  have h : (Set.range (leadBlock (n := n) q))ᶜ.domRestrict (leadCore p n q) =
      fun _ => (0 : Measure (Fin n → ℝ)) := by
    funext x
    have hx : (x : Parisi.Block 1 n) ∉ Set.range (leadBlock (n := n) q) := x.2
    simp [leadCore, hx]
  rw [h]
  exact measurable_const

private theorem block_measurable (n : ℕ) :
    Measurable (fun R : Parisi.Arr => Parisi.block n R) := by
  show Measurable (fun R : Parisi.Arr => fun (i j : Fin n) => R i.val j.val)
  fun_prop

private theorem sampled_bad_null {r n : ℕ} (m : Fin r → ℝ) (q : Grid r)
    (hleaf : Measurable (leafArray q))
    (hw : Measurable (fun w : Law (Branches r) => (replicas w).toMeasure.map (leafArray q))) :
    sampled m q {R : Parisi.Arr | Parisi.block n R ∉ Set.range (leadBlock (n := n) q)} = 0 := by
  have hS : MeasurableSet (Set.range (leadBlock (n := n) q)) :=
    (Set.countable_range (leadBlock (n := n) q)).measurableSet
  have hT : MeasurableSet {R : Parisi.Arr | Parisi.block n R ∉ Set.range (leadBlock (n := n) q)} :=
    (block_measurable n) hS.compl
  have hae : AEMeasurable (fun w : Law (Branches r) => (replicas w).toMeasure.map (leafArray q))
      (weightLaw m).toMeasure := hw.aemeasurable
  unfold Parisi.Cascade.sampled
  rw [Measure.bind_apply hT hae]
  have hzero : ∀ w : Law (Branches r),
      ((replicas w).toMeasure.map (leafArray q))
        {R : Parisi.Arr | Parisi.block n R ∉ Set.range (leadBlock (n := n) q)} = 0 := by
    intro w
    rw [Measure.map_apply hleaf hT]
    have hempty : leafArray q ⁻¹' {R : Parisi.Arr | Parisi.block n R ∉ Set.range (leadBlock (n := n) q)}
        = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun α hα => ?_
      have hmem : Parisi.block n (leafArray q α) ∈ Set.range (leadBlock (n := n) q) :=
        ⟨leading n α, leadBlock_eq q α⟩
      exact hα hmem
    rw [hempty, measure_empty]
  simp only [hzero, lintegral_zero]

public theorem SampleKernel : Parisi.FiniteRecursion.SampleKernelStatement := by
  unfold Parisi.FiniteRecursion.SampleKernelStatement
  intro rep maps p r n m q
  obtain ⟨hleaf, hw⟩ := (maps rep).2 r q
  have hbad := sampled_bad_null (n := n) m q hleaf hw
  have hsub : {R : Parisi.Arr | ¬ blockKernel p n R = leadCore p n q (Parisi.block n R)} ⊆
      {R : Parisi.Arr | Parisi.block n R ∉ Set.range (leadBlock (n := n) q)} := by
    intro R hR hmem
    apply hR
    have h1 : leadCore p n q (Parisi.block n R) = leadKernel p n (Parisi.block n R) := by
      simp [leadCore, hmem]
    rw [h1]
    rfl
  have hae0 : ∀ᵐ R ∂(sampled m q), blockKernel p n R = leadCore p n q (Parisi.block n R) :=
    ae_iff.mpr (measure_mono_null hsub hbad)
  have hae : blockKernel p n =ᵐ[sampled m q] (fun R => leadCore p n q (Parisi.block n R)) :=
    hae0
  have hg : Measurable (fun R : Parisi.Arr => leadCore p n q (Parisi.block n R)) :=
    (leadCore_measurable p n q).comp (block_measurable n)
  exact hg.aemeasurable.congr hae.symm

end Parisi.FiniteRecursion.Proofs
