module
public import Parisi.Regression.Statements.Moments

namespace Parisi.Regression.Proofs

open MeasureTheory
open Parisi.Local

private lemma regSection_nonneg {C : Radius} (p : Parameters) (s : RegSite C) (q : ℝ) (a : ℕ)
    (x : RegInput s.U) : 0 ≤ Parisi.regSection p s q a x := by
  unfold Parisi.regSection
  exact integral_nonneg fun τ => (Real.exp_pos _).le

private lemma regSection_norm_integral {C : Radius} (p : Parameters) (s : RegSite C) (q : ℝ) (a : ℕ)
    (x : RegInput s.U) :
    (∫ τ, ‖Parisi.regExpMark q a (Parisi.regOldMap p s (x, τ))‖
        ∂(Parisi.replicas (Parisi.regTilt p s x)).toMeasure) =
      Parisi.regSection p s q a x := by
  unfold Parisi.regSection
  congr 1
  funext τ
  exact Real.norm_of_nonneg (Real.exp_pos _).le

public theorem RegNestedExp : Parisi.RegNestedExpStatement := by
  intro p C s q a hOne hMeas hInner

  have hmark : ∀ x : RegInput s.U,
      Integrable (fun τ => Parisi.regExpMark q a (Parisi.regOldMap p s (x, τ)))
        (Parisi.replicas (Parisi.regTilt p s x)).toMeasure := by
    intro x
    exact (hOne (Parisi.regTilt p s x) a
      (fun σ => Real.exp (q * Parisi.regY (fun j => Real.sqrt (Parisi.regV p s j) * x.2 j) σ))).1

  have hFmeas : StronglyMeasurable
      (fun z : Parisi.Noise s.U => ∫ g, Parisi.regSection p s q a (z, g) ∂(Parisi.iid s.U).toMeasure) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right hMeas

  have hFint : Integrable
      (fun z : Parisi.Noise s.U => ∫ g, Parisi.regSection p s q a (z, g) ∂(Parisi.iid s.U).toMeasure)
      (Parisi.iid (Parisi.Features s.U)).toMeasure := by
    refine Integrable.mono' (integrable_const (Parisi.regCost p C q)) hFmeas.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun g => regSection_nonneg p s q a (z, g))]
    exact (hInner z).2

  have hm_int : ∀ z : Parisi.Noise s.U,
      Integrable (fun g => ∫ τ, ‖Parisi.regExpMark q a (Parisi.regOldMap p s ((z, g), τ))‖
        ∂(Parisi.replicas (Parisi.regTilt p s (z, g))).toMeasure) (Parisi.iid s.U).toMeasure := by
    intro z
    exact (hInner z).1.congr (ae_of_all _ fun g => (regSection_norm_integral p s q a (z, g)).symm)
  have hnested_int : Integrable
      (fun z : Parisi.Noise s.U => ∫ g, (∫ τ, ‖Parisi.regExpMark q a (Parisi.regOldMap p s ((z, g), τ))‖
        ∂(Parisi.replicas (Parisi.regTilt p s (z, g))).toMeasure) ∂(Parisi.iid s.U).toMeasure)
      (Parisi.iid (Parisi.Features s.U)).toMeasure :=
    hFint.congr (ae_of_all _ fun z =>
      (integral_congr_ae (ae_of_all _ fun g => regSection_norm_integral p s q a (z, g))).symm)
  refine ⟨?_, ?_⟩
  · unfold Parisi.regNested
    dsimp only
    exact ⟨fun x => hmark x, hm_int, hnested_int⟩
  · show ∫ z, (∫ g, Parisi.regSection p s q a (z, g) ∂(Parisi.iid s.U).toMeasure)
        ∂(Parisi.iid (Parisi.Features s.U)).toMeasure ≤ Parisi.regCost p C q
    calc _ ≤ ∫ _z, Parisi.regCost p C q ∂(Parisi.iid (Parisi.Features s.U)).toMeasure :=
          integral_mono hFint (integrable_const _) fun z => (hInner z).2
      _ = Parisi.regCost p C q := by simp

end Parisi.Regression.Proofs
