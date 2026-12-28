module
public import Parisi.Regression.Statements.Tests

namespace Parisi.Regression.Proofs

open MeasureTheory

private lemma measurable_weighted_site {V : Type} [Fintype V] (w : V → ℝ) (i j : ℕ) :
    Measurable (fun σ : ℕ → Parisi.Spin V => Parisi.weighted w σ i j) := by
  unfold Parisi.weighted Parisi.u
  refine Finset.measurable_sum _ (fun x _ => ?_)
  have hi : Measurable (fun σ : ℕ → Parisi.Spin V => σ i) := measurable_pi_apply i
  have hj : Measurable (fun σ : ℕ → Parisi.Spin V => σ j) := measurable_pi_apply j
  have hx : Measurable (fun f : Parisi.Spin V => f x) := measurable_pi_apply x
  have hs : Measurable Parisi.sign := Measurable.of_discrete
  refine measurable_const.mul (Measurable.mul ?_ ?_)
  · exact hs.comp (hx.comp hi)
  · exact hs.comp (hx.comp hj)

private lemma measurable_test_read {V : Type} [Fintype V] {n : ℕ} (w : V → ℝ)
    (F : Parisi.Local.Test n) (hF : Continuous F) :
    Measurable (fun σ : ℕ → Parisi.Spin V =>
      F (fun i : Parisi.Local.Pairs n => Parisi.weighted w σ i.val.1.val i.val.2.val)) :=
  hF.measurable.comp
    (Measurable.of_eval (f := fun σ (i : Parisi.Local.Pairs n) =>
      Parisi.weighted w σ i.val.1.val i.val.2.val)
      (fun i => measurable_weighted_site w i.val.1.val i.val.2.val))

private lemma measurable_regSpinF {C : Parisi.Local.Radius} {n : ℕ} (s : Parisi.RegSite C)
    (F : Parisi.Local.Test n) (hF : Continuous F) :
    Measurable (Parisi.regSpinF s F) := by
  unfold Parisi.regSpinF Parisi.Local.readOff Parisi.regR
  exact Complex.continuous_ofReal.measurable.comp (measurable_test_read (Parisi.regK s) F hF)

private lemma regSpinF_norm_le {C : Parisi.Local.Radius} {n : ℕ} (s : Parisi.RegSite C)
    (F : Parisi.Local.Test n) (M : ℝ)
    (hb : ∀ u : Parisi.Local.Pairs n → ℝ, (∀ j, |u j| ≤ C.val) → |F u| ≤ M)
    (hR : ∀ τ a b, |Parisi.regR s τ a b| ≤ C.val) (τ : Parisi.RegSample s.U) :
    ‖Parisi.regSpinF s F τ‖ ≤ M := by
  unfold Parisi.regSpinF Parisi.Local.readOff
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hb (fun i => Parisi.regR s τ i.val.1.val i.val.2.val) (fun j => hR τ _ _)

public theorem RegSpinBound : Parisi.RegSpinBoundStatement := by
  unfold Parisi.RegSpinBoundStatement
  intro p C s n F M hT hR hMu
  unfold Parisi.regTestBound at hT
  unfold Parisi.regRange at hR
  obtain ⟨hFc, hM0, hFb⟩ := hT
  obtain ⟨_, hRb⟩ := hR
  have hb : ∀ τ : Parisi.RegSample s.U, ‖Parisi.regSpinF s F τ‖ ≤ M :=
    regSpinF_norm_le s F M hFb hRb
  have hmeas : Measurable (Parisi.regSpinF s F) := measurable_regSpinF s F hFc
  have hc : ‖(↑(Parisi.regMu p s F) : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hMu
  have hcm : Measurable (Parisi.regCenterTest p s F) := by
    unfold Parisi.regCenterTest
    exact hmeas.sub measurable_const
  refine ⟨?_, ?_⟩
  · unfold Parisi.regBounded
    exact ⟨hmeas, hM0, hb⟩
  · unfold Parisi.regBounded
    refine ⟨hcm, by linarith, fun τ => ?_⟩
    have h1 := norm_sub_le (Parisi.regSpinF s F τ) (↑(Parisi.regMu p s F) : ℂ)
    have h2 := hb τ
    show ‖Parisi.regSpinF s F τ - ↑(Parisi.regMu p s F)‖ ≤ 2 * M
    linarith

end Parisi.Regression.Proofs
