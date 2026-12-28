module
public import Parisi.AuxKernel.Statements.Fields

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

theorem akLinear_of_gaussian (hg : GaussianStatement) (I : Type) [Fintype I] (b : I → ℝ) :
    MeasurePreserving (Local.lin b) (iid I).toMeasure
      (gaussianReal 0 (Local.sqNorm b).toNNReal) := by
  exact ⟨by unfold Local.lin; fun_prop, (hg.2.2.2.1 I b b).1⟩

theorem akStepLaw_of_identity (hg : GaussianStatement) (hd : AKGridStatement)
    (hi : AKStepIdentityStatement) : AKStepLawStatement := by
  intro d L a
  have h (σ) : MeasurePreserving (fun z => akStep a z σ)
      (iid (Torus d L)).toMeasure (gaussianReal 0 (delta d * sizeSq a).toNNReal) := by
    obtain ⟨he,hv⟩ := hi d L (hd d).2.1 a σ
    rw [funext he, ← hv]
    exact akLinear_of_gaussian hg _ _
  exact ⟨measurable_pi_iff.mpr (fun σ => (h σ).measurable), h⟩

theorem akTwistLaw_of_projection (hg : GaussianStatement) (hd : AKGridStatement)
    (hi : AKStepIdentityStatement) (hp : AKPathProjectionStatement)
    (hs : AKPathSumStatement) (hr : AKStackRowStatement) : AKTwistLawStatement := by
  intro d L a σ w α
  obtain ⟨he,hv⟩ := hi d L (hd d).2.1 a σ
  let b := fun j : Fin (depth d) × Torus d L => akRow a σ j.2
  have hh : (fun z => twist a (leafField (w,z) α) σ) = Local.lin b ∘ akPull α := by
    funext z
    rw [hs]
    simp_rw [he]
    exact (hr d L (akRow a σ)).1 (pathMarks α z)
  have hb : Local.sqNorm b = akV a := by
    rw [(hr d L (akRow a σ)).2, hv, akV, mul_assoc]
  rw [hh, ← hb]
  exact (akLinear_of_gaussian hg _ b).comp (hp d L α)

theorem akSiteField_of_projection (hg : GaussianStatement)
    (hp : AKPathProjectionStatement) (hs : AKPathSiteLawStatement) : AKSiteFieldStatement := by
  intro d L hδ w α
  exact (hs hg d L hδ).comp (hp d L α)

theorem akMarkPair_of_flat (hf : AKFlatMarksStatement)
    (hi : AKIidPairStatement) : AKMarkPairStatement := by
  classical
  intro d L α β x y i j
  let a : AKVertex d × Torus d L := (⟨i, child α i⟩, x)
  let b : AKVertex d × Torus d L := (⟨j, child β j⟩, y)
  have h := hi _ _ _ _ (hf d L) a b
  have hab : a = b ↔ i = j ∧ child α i = child β i ∧ x = y := by
    by_cases hij : i = j
    · subst j
      simp [a, b]
    · have hne : a ≠ b := fun e => hij (congrArg (fun u => u.1.1) e)
      simp [hne, hij]
  rw [show (if a = b then (1:ℝ) else 0) =
    (if i = j ∧ child α i = child β i ∧ x = y then 1 else 0) by simp only [hab]] at h
  exact h

theorem akFieldCov_of_pairs (hd : AKGridStatement) (hm : AKMarkPairStatement)
    (hs : AKSumCovStatement) : AKFieldCovStatement :=
  fun d L w α β x y => hs d L (hd d).2.1 w α β x y (hm d L α β x y)

theorem akJointLaw_of_add (hg : GaussianStatement) (hp : AKProfileLawStatement)
    (ht : AKTwistLawStatement) (ha : AKAddLawStatement) : AKJointLawStatement := by
  intro p d L K a w
  have h (s : Spin (Torus d L) × Leaves d) :
      MeasurePreserving (fun z => akH p K a w (z,s))
        (akGaussLaw d L) (gaussianReal 0 (akVar p K a)) :=
    ha _ _ _ _ _ _ _ _ (hp hg p d L K s.1) (ht d L a s.1 w s.2)
  exact ⟨measurable_from_prod_countable_left fun s => (h s).measurable, h⟩

theorem akLeafAverage_of_twist (ht : AKTwistLawStatement) (hd : AKGridStatement)
    (he : AKExpMeanStatement) : AKLeafAverageStatement := by
  intro d L a w σ
  have hv : 0 ≤ akV a :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hd d).2.1.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact he _ _ (akMarksLaw d L) w (akV a) hv
    (fun z α => twist a (leafField (w,z) α) σ) (ht d L a σ w)

end Parisi
