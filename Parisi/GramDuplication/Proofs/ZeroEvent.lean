module
public import Parisi.GramDuplication.Statements.Pivot

namespace Parisi.GramDuplication.Proofs

open MeasureTheory Set

private lemma zeroEvent_measurable_coord (i j : ℕ) :
    Measurable (fun R : Parisi.Arr => R i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma zeroEvent_measurable_block (n : ℕ) :
    Measurable (fun R : Parisi.Arr => Parisi.block n R) := by
  unfold Parisi.block
  refine Measurable.of_eval fun (i : Fin n) => Measurable.of_eval fun (j : Fin n) => ?_
  exact zeroEvent_measurable_coord i.val j.val

private lemma zeroEvent_indicator_abs_le {X : Type} (s : Set X) (x : X) :
    |s.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ s <;> simp [Set.indicator, h]

private lemma zeroEvent_integral_block (P : Parisi.Law Parisi.Arr) {n : ℕ}
    (A : Set (Parisi.Block 1 n)) (hA : MeasurableSet A) :
    ∫ R, A.indicator (fun _ => (1 : ℝ)) (Parisi.block n R) ∂P.toMeasure
      = P.toMeasure.real (Parisi.block n ⁻¹' A) := by
  have hm : MeasurableSet (Parisi.block n ⁻¹' A) := zeroEvent_measurable_block n hA
  calc ∫ R, A.indicator (fun _ => (1 : ℝ)) (Parisi.block n R) ∂P.toMeasure
      = ∫ R, (Parisi.block n ⁻¹' A).indicator (fun _ => (1 : ℝ)) R ∂P.toMeasure := by
        congr 1
    _ = P.toMeasure.real (Parisi.block n ⁻¹' A) := integral_indicator_one hm

private lemma zeroEvent_integral_coord (P : Parisi.Law Parisi.Arr) (i j : ℕ)
    (t : Set Parisi.Signed) (ht : MeasurableSet t) :
    ∫ R, t.indicator (fun _ => (1 : ℝ)) (R i j) ∂P.toMeasure
      = P.toMeasure.real {R : Parisi.Arr | R i j ∈ t} := by
  have hs : MeasurableSet {R : Parisi.Arr | R i j ∈ t} := zeroEvent_measurable_coord i j ht
  calc ∫ R, t.indicator (fun _ => (1 : ℝ)) (R i j) ∂P.toMeasure
      = ∫ R, {R : Parisi.Arr | R i j ∈ t}.indicator (fun _ => (1 : ℝ)) R ∂P.toMeasure := by
        congr 1
    _ = P.toMeasure.real {R : Parisi.Arr | R i j ∈ t} := integral_indicator_one hs

private lemma zeroEvent_integral_joint (P : Parisi.Law Parisi.Arr) (n i j : ℕ)
    (A : Set (Parisi.Block 1 n)) (hA : MeasurableSet A)
    (t : Set Parisi.Signed) (ht : MeasurableSet t) :
    ∫ R, A.indicator (fun _ => (1 : ℝ)) (Parisi.block n R)
        * t.indicator (fun _ => (1 : ℝ)) (R i j) ∂P.toMeasure
      = P.toMeasure.real ((Parisi.block n ⁻¹' A) ∩ {R : Parisi.Arr | R i j ∈ t}) := by
  have hs : MeasurableSet {R : Parisi.Arr | R i j ∈ t} := zeroEvent_measurable_coord i j ht
  have hm : MeasurableSet ((Parisi.block n ⁻¹' A) ∩ {R : Parisi.Arr | R i j ∈ t}) :=
    (zeroEvent_measurable_block n hA).inter hs
  calc ∫ R, A.indicator (fun _ => (1 : ℝ)) (Parisi.block n R)
        * t.indicator (fun _ => (1 : ℝ)) (R i j) ∂P.toMeasure
      = ∫ R, ((Parisi.block n ⁻¹' A) ∩ {R : Parisi.Arr | R i j ∈ t}).indicator
          (fun _ => (1 : ℝ)) R ∂P.toMeasure := by
        congr 1
        funext R
        by_cases h1 : Parisi.block n R ∈ A <;> by_cases h2 : R i j ∈ t <;>
          simp [Set.indicator, h1, h2]
    _ = P.toMeasure.real ((Parisi.block n ⁻¹' A) ∩ {R : Parisi.Arr | R i j ∈ t}) :=
        integral_indicator_one hm

public theorem ZeroEvent : Parisi.GramDuplication.ZeroEventStatement := by
  unfold Parisi.GramDuplication.ZeroEventStatement Parisi.GramDuplication.link
  intro P hP n hn A hA t ht
  unfold Parisi.Cascade.BorelGG at hP
  have hFm : Measurable (A.indicator (fun _ : Parisi.Block 1 n => (1 : ℝ))) :=
    measurable_const.indicator hA
  have hfm : Measurable (t.indicator (fun _ : Parisi.Signed => (1 : ℝ))) :=
    measurable_const.indicator ht
  have h1 := hP n hn (A.indicator (fun _ => (1 : ℝ))) (t.indicator (fun _ => (1 : ℝ)))
    hFm hfm ⟨1, zeroEvent_indicator_abs_le A⟩ ⟨1, zeroEvent_indicator_abs_le t⟩
  have hs : ∑ i ∈ Finset.Ico 1 n,
      ∫ R, A.indicator (fun _ => (1 : ℝ)) (Parisi.block n R)
          * t.indicator (fun _ => (1 : ℝ)) (R 0 i) ∂P.toMeasure
      = ∑ i ∈ Finset.Ico 1 n, P.toMeasure.real ((Parisi.block n ⁻¹' A) ∩ {R : Parisi.Arr | R 0 i ∈ t}) :=
    Finset.sum_congr rfl fun i _ => zeroEvent_integral_joint P n 0 i A hA t ht
  rw [zeroEvent_integral_joint P n 0 n A hA t ht, zeroEvent_integral_block P A hA,
    zeroEvent_integral_coord P 0 1 t ht, hs] at h1
  exact h1

end Parisi.GramDuplication.Proofs
