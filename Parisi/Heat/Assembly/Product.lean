module
public import Parisi.Heat.Statements.Product
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

public section
open MeasureTheory Set
namespace Parisi.Heat
open Parisi.Local

theorem productControl_of_boxes (hm : MomentsStatement) (hb : BoxEstimateStatement)
    (hc : BoxContinuityStatement) : ProductControlStatement := by
  intro I _ _ f hf hdom
  obtain ⟨C, hC, h⟩ := hdom
  have control (g : (I → ℝ) → ℝ) (hg : ∀ x, |g x| ≤ envelope C x) : boxControl g := by
    intro R hR
    obtain ⟨D, hD⟩ := hb I C R hC hR
    exact ⟨envelope D, hm I D, fun q hq z => (hg _).trans (hD q hq z)⟩
  refine ⟨hc I f hf.continuous (control f fun x => (h x).1), fun i => ?_⟩
  have hbox : boxControl (pureSecond f i) := control _ (fun x =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans ((h x).2 i))
  refine ⟨hc I _ ?_ hbox, hbox⟩
  have h₁ : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp hf |>.2.2
  have h₂ := (contDiff_one_iff_fderiv.mp h₁).2
  exact (h₂.clm_apply (continuous_const (y := Pi.single i 1))).clm_apply continuous_const

theorem conditional_of_scalar (hs : ScalarStatement) (hl : LineStatement)
    (hc : SliceCalculusStatement) (hb : SliceBoundStatement) : ConditionalStatement := by
  intro I _ _ f hf hdom q i u hu r
  obtain ⟨C, hC, h⟩ := hdom
  obtain ⟨hd, hline⟩ := hl I q i r
  obtain ⟨hg, hd₁, hd₂⟩ := hc I f hf q i r hd hline
  obtain ⟨D, hD, hbound⟩ := hb I q i r C hC
  have htest : scalarTest (slice f q i r) := by
    refine ⟨hg, D, hD, fun y => ?_⟩
    rw [hd₁ y, hd₂]
    have hjet := ((h (line q i r y)).2 i).trans (hbound y)
    exact ⟨(h _).1.trans (hbound y),
      (le_add_of_nonneg_right (abs_nonneg _)).trans hjet,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hjet⟩
  have hder := hs _ htest u hu
  unfold varDeriv at hder
  rw [hd₂] at hder
  exact hder

theorem disintegrate_of_split (hs : SplitStatement) (hu : UpdatePointStatement) :
    DisintegrateStatement := by
  intro I _ _ g hg q i u
  have h := (hs I i _ (hg.2 (Function.update q i u))).2
  simp only [hu I q i u] at h
  exact h

theorem outerBound_of_split (hs : SplitStatement) (hu : UpdatePointStatement)
    (hb : UpdatedBoxStatement) : OuterBoundStatement := by
  intro I _ _ g hg q i hi
  obtain ⟨B, hB, hmaj⟩ := hb I g hg q i hi
  obtain ⟨hae, hint, _⟩ := hs I i B hB
  refine ⟨_, hint, ?_⟩
  exact hae.mono fun r hr u hmem => by
    unfold innerMean amp slice
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hr
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, ← hu I q i u z r]
      exact hmaj u hmem _

theorem outerDerivative_of_secants (hb : SecantBoundStatement)
    (hd : IntegrateSecantsStatement) : OuterDerivativeStatement := by
  intro X _ μ _ F G a ha hi hder hbound
  obtain ⟨B, hB, hmaj⟩ := hbound
  refine hd X μ F G a ha hi (hder a ha) ⟨B, hB, ?_⟩
  exact hmaj.mono fun r hr => hb (fun u => F u r) (fun u => G u r) a (B r) ha
    (fun u hu => hder u hu r) hr

theorem coordinate_of_conditional (hp : ProductControlStatement) (hs : DisintegrateStatement)
    (hc : ConditionalStatement) (hb : OuterBoundStatement) (hd : OuterDerivativeStatement) :
    CoordinateStatement := by
  intro I _ _ f hf hdom q hq i
  obtain ⟨hr, hjet⟩ := hp I f hf hdom
  have h₁ := hs I f hr q i
  have h₂ := hs I (pureSecond f i) (hjet i).1 q i
  have hder := hd _ (iid (Rest i)).toMeasure (innerMean f q i)
    (innerMean (pureSecond f i) q i) (q i) (hq i)
    (fun u _ => ⟨(h₁ u).1, (h₂ u).1⟩) (hc I f hf hdom q i)
    (hb I _ (hjet i).2 q i (hq i))
  have hm := funext fun u => (h₁ u).2
  rw [hm, (h₂ (q i)).2, Function.update_eq_self] at hder
  exact hder

end Parisi.Heat
