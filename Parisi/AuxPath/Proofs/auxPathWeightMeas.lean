module
public import Parisi.AuxPath.Statements.Density

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Parisi.AuxPath Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma measurable_posAt_pair (s : ℝ) (j k : ℕ) :
    Measurable (fun p : Parisi.Spatial.Vec d L × Hist d L j => posAt s p.1 p.2 k) := by
  rw [measurable_pi_iff]
  intro a
  show Measurable fun p : Parisi.Spatial.Vec d L × Hist d L j =>
    p.1 a + s * Real.sqrt (Parisi.Spatial.delta d) * ∑ i : Fin j, if i.val < k then p.2 i a else 0
  refine Measurable.add ((measurable_pi_apply a).comp measurable_fst) ?_
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ (fun i _ => ?_)
  by_cases h : i.val < k
  · simp only [h, ite_true]
    exact (measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_snd)
  · simp only [h, ite_false]
    exact measurable_const

private lemma measurable_posAt_comp {X : Type} [MeasurableSpace X] (s : ℝ) (j k : ℕ)
    {P : X → Parisi.Spatial.Vec d L} {W : X → Hist d L j}
    (hP : Measurable P) (hW : Measurable W) :
    Measurable fun q => posAt s (P q) (W q) k :=
  (measurable_posAt_pair s j k).comp (hP.prodMk hW)

private lemma measurable_twist_one (σ : Parisi.Spin (Parisi.Torus d L)) :
    Measurable fun v : Parisi.Spatial.Vec d L => Parisi.Spatial.twist (fun _ => 1) v σ := by
  unfold Parisi.Spatial.twist
  refine Finset.measurable_sum _ (fun x _ => ?_)
  exact ((measurable_pi_apply x).const_mul _).mul_const _

private lemma measurable_integral_backward (s : ℝ) (j : ℕ) (c : ℝ)
    (ih : Measurable fun q : (Parisi.Spin (Parisi.Torus d L) → ℝ) × Parisi.Spatial.Vec d L =>
      backward q.1 s j q.2) :
    Measurable fun q : (Parisi.Spin (Parisi.Torus d L) → ℝ) × Parisi.Spatial.Vec d L =>
      ∫ y, Real.exp (c * backward q.1 s j
          (fun a => q.2 a + s * Real.sqrt (Parisi.Spatial.delta d) * y a))
        ∂(Parisi.iid (Parisi.Torus d L)).toMeasure := by
  have hΦ : Measurable fun p : ((Parisi.Spin (Parisi.Torus d L) → ℝ) × Parisi.Spatial.Vec d L)
      × Parisi.Spatial.Vec d L =>
      ((p.1.1, fun a => p.1.2 a + s * Real.sqrt (Parisi.Spatial.delta d) * p.2 a) :
        (Parisi.Spin (Parisi.Torus d L) → ℝ) × Parisi.Spatial.Vec d L) := by
    refine (measurable_fst.comp measurable_fst).prodMk ?_
    rw [measurable_pi_iff]
    intro a
    exact ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)).add
      (((measurable_pi_apply a).comp measurable_snd).const_mul _)
  have hF : StronglyMeasurable fun p : ((Parisi.Spin (Parisi.Torus d L) → ℝ) ×
      Parisi.Spatial.Vec d L) × Parisi.Spatial.Vec d L =>
      Real.exp (c * backward p.1.1 s j
        (fun a => p.1.2 a + s * Real.sqrt (Parisi.Spatial.delta d) * p.2 a)) := by
    refine Measurable.stronglyMeasurable (Measurable.exp (Measurable.const_mul ?_ c))
    exact ih.comp hΦ
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right' hF).measurable

private lemma measurable_backward_pair (s : ℝ) (j : ℕ) :
    Measurable fun q : (Parisi.Spin (Parisi.Torus d L) → ℝ) × Parisi.Spatial.Vec d L =>
      backward q.1 s j q.2 := by
  induction j with
  | zero =>
    have h : Measurable fun q : (Parisi.Spin (Parisi.Torus d L) → ℝ) × Parisi.Spatial.Vec d L =>
        ∑ σ, Real.exp (q.1 σ + Parisi.Spatial.twist (fun _ => 1) q.2 σ) := by
      refine Finset.measurable_sum _ (fun σ _ => ?_)
      exact (((measurable_pi_apply σ).comp measurable_fst).add
        ((measurable_twist_one σ).comp measurable_snd)).exp
    exact h.log
  | succ j ih =>
    exact ((measurable_integral_backward s j
      (((levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) / levels d) ih).log).div_const _

private lemma measurable_backward_comp {X : Type} [MeasurableSpace X] (s : ℝ) (n : ℕ)
    {H : X → Parisi.Spin (Parisi.Torus d L) → ℝ} {P : X → Parisi.Spatial.Vec d L}
    (hH : Measurable H) (hP : Measurable P) :
    Measurable fun q => backward (H q) s n (P q) :=
  (measurable_backward_pair s n).comp (hH.prodMk hP)

private lemma measurable_logD_comp {X : Type} [MeasurableSpace X] (s : ℝ) (j : ℕ)
    (σ : Parisi.Spin (Parisi.Torus d L))
    {H : X → Parisi.Spin (Parisi.Torus d L) → ℝ} {x : X → Parisi.Spatial.Vec d L}
    {W : X → Hist d L j}
    (hH : Measurable H) (hx : Measurable x) (hW : Measurable W) :
    Measurable fun q => logD (H q) s j (x q) (W q) σ := by
  have h1 : Measurable fun q => endEnergy (H q) (posAt s (x q) (W q) j) σ := by
    unfold endEnergy
    exact ((measurable_pi_apply σ).comp hH).add
      ((measurable_twist_one σ).comp (measurable_posAt_comp s j j hx hW))
  have h2 : Measurable fun q => m d j * backward (H q) s j (x q) :=
    (measurable_backward_comp s j hH hx).const_mul _
  have h3 : Measurable fun q => (∑ k ∈ Finset.range j,
      backward (H q) s (j - (k + 1)) (posAt s (x q) (W q) (k + 1))) / (levels d : ℝ) := by
    refine Measurable.div_const ?_ _
    exact Finset.measurable_sum _ (fun k _ =>
      measurable_backward_comp s (j - (k + 1)) hH (measurable_posAt_comp s j (k + 1) hx hW))
  exact (h1.sub h2).sub h3

public theorem auxPathWeightMeas : Parisi.auxPathWeightMeasStatement := by
  unfold Parisi.auxPathWeightMeasStatement
  intro d L _ s j _ A _ H x F hH hx hF
  unfold weight
  refine Finset.measurable_sum _ (fun σ _ => ?_)
  refine (Measurable.exp (measurable_logD_comp s j σ
    (hH.comp measurable_fst) (hx.comp measurable_fst) measurable_snd)).mul ?_
  exact hF.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

end Parisi.AuxPath.Proofs
