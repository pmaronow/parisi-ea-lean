-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK011

open Set Filter
open scoped ContDiff
open SpinGlass.BP.GK

def Good {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (D : Set X) (g : X → F) : Prop :=
  ContDiffOn ℝ n g D ∧ ∃ C : ℝ, ∀ z ∈ D, ‖iteratedFDerivWithin ℝ n g D z‖ ≤ C

section Closure

variable {X F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem good_congr {D : Set X} {n : ℕ} {g h : X → F}
    (hEq : ∀ z ∈ D, h z = g z) (hg : Good n D g) : Good n D h := by
  refine ⟨hg.1.congr hEq, ?_⟩
  obtain ⟨C, hC⟩ := hg.2
  refine ⟨C, fun z hz => ?_⟩
  rw [iteratedFDerivWithin_congr (fun x hx => hEq x hx) hz n]
  exact hC z hz

theorem good_comp (g : F →L[ℝ] G) {D : Set X} {n : ℕ} {h : X → F}
    (hD : UniqueDiffOn ℝ D) (hh : Good n D h) : Good n D (fun z ↦ g (h z)) := by
  refine ⟨g.contDiff.comp_contDiffOn hh.1, ?_⟩
  obtain ⟨C, hC⟩ := hh.2
  refine ⟨‖g‖ * C, fun z hz => ?_⟩
  have e := g.iteratedFDerivWithin_comp_left (i := n) (hh.1.contDiffWithinAt hz) hD hz
    (by norm_cast)
  have e' : iteratedFDerivWithin ℝ n (fun z ↦ g (h z)) D z
      = iteratedFDerivWithin ℝ n (g ∘ h) D z := rfl
  rw [e', e]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le g _).trans
    (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _))

theorem good_add {D : Set X} {n : ℕ} {g h : X → F} (hD : UniqueDiffOn ℝ D)
    (hg : Good n D g) (hh : Good n D h) : Good n D (fun z ↦ g z + h z) := by
  refine ⟨hg.1.add hh.1, ?_⟩
  obtain ⟨C, hC⟩ := hg.2
  obtain ⟨C', hC'⟩ := hh.2
  refine ⟨C + C', fun z hz => ?_⟩
  have e : iteratedFDerivWithin ℝ n (g + h) D z
      = iteratedFDerivWithin ℝ n g D z + iteratedFDerivWithin ℝ n h D z :=
    iteratedFDerivWithin_add_apply (hg.1.contDiffWithinAt hz) (hh.1.contDiffWithinAt hz) hD hz
  show ‖iteratedFDerivWithin ℝ n (g + h) D z‖ ≤ C + C'
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hC z hz) (hC' z hz))

theorem good_sum {ι : Type} (u : Finset ι) {D : Set X} {n : ℕ} {h : ι → X → F}
    (hD : UniqueDiffOn ℝ D) (hh : ∀ i, Good n D (h i)) :
    Good n D (fun z ↦ ∑ i ∈ u, h i z) := by
  choose C hC using fun i => (hh i).2
  refine ⟨ContDiffOn.sum fun i _ => (hh i).1, ∑ i ∈ u, C i, fun z hz => ?_⟩
  have hfun : (fun z ↦ ∑ i ∈ u, h i z) = ∑ i ∈ u, h i := by
    funext w; simp [Finset.sum_apply]
  have e : iteratedFDerivWithin ℝ n (fun z ↦ ∑ i ∈ u, h i z) D z
      = ∑ i ∈ u, iteratedFDerivWithin ℝ n (h i) D z := by
    rw [hfun]
    exact iteratedFDerivWithin_sum_apply hD hz
      (fun j _ => (hh j).1.contDiffWithinAt hz)
  rw [e]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i z hz)

theorem good_smul (c : ℝ) {D : Set X} {n : ℕ} {h : X → ℝ} (hD : UniqueDiffOn ℝ D)
    (hh : Good n D h) : Good n D (fun z ↦ c * h z) := by
  have := good_comp (c • ContinuousLinearMap.id ℝ ℝ) hD hh
  refine good_congr (fun z _ => ?_) this
  simp

theorem clm_eq_sum {ι : Type} [Fintype ι] {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] (b : Module.Basis ι ℝ M) (L : M →L[ℝ] ℝ) :
    L = ∑ i, L (b i) • (b.coord i).toContinuousLinearMap := by
  ext m
  conv_lhs => rw [← b.sum_repr m]
  rw [map_sum]
  simp [Module.Basis.coord_apply, smul_eq_mul, mul_comm]

end Closure

section Main

theorem heat_jets_good {V E : Type} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Set E) (R : ℝ) (hconv : Convex ℝ s) (hint : (interior s).Nonempty)
    (hR : 0 < R)
    (hFJC : FieldJetClosure) (hSl : HeatAverageSlices)
    (hGEM : GaussianExponentialMoment) (hRID : RelativeIntegralDerivative)
    (hPD : ProductDerivative)
    (hHT : ∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
      ∀ x ρ, 0 ≤ ρ → HasGridHeatDerivative f x ρ) :
    ∀ n : ℕ, ∀ G : E × (V → ℝ) → ℝ, ExponentialJetsOn s G →
      Good n (Icc 0 R ×ˢ s) (heatAverage G) := by
  have hDconv : Convex ℝ (Icc 0 R ×ˢ s) := (convex_Icc 0 R).prod hconv
  have hDint : (interior (Icc 0 R ×ˢ s)).Nonempty := by
    rw [interior_prod_eq, interior_Icc]
    exact (Set.nonempty_Ioo.2 hR).prod hint
  have hD : UniqueDiffOn ℝ (Icc 0 R ×ˢ s) := uniqueDiffOn_convex hDconv hDint
  intro n
  induction n with
  | zero =>
    intro G hG
    obtain ⟨C, hC⟩ := (hSl hGEM hRID hHT V E s R hconv hint hR G hG).2.1
    refine ⟨contDiffOn_zero.2 (hSl hGEM hRID hHT V E s R hconv hint hR G hG).1, C,
      fun z hz => ?_⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
    exact hC z hz
  | succ n ih =>
    intro G hG
    obtain ⟨hJ1, hJ2⟩ := hFJC V E s hconv hint G hG
    have hS := hSl hGEM hRID hHT V E s R hconv hint hR G hG

    have hDex : ∀ z : ℝ × E, ∃ T : E →L[ℝ] ℝ, z ∈ Icc 0 R ×ˢ s →
        (HasFDerivWithinAt (fun e ↦ heatAverage G (z.1, e)) T s z.2 ∧
          ∀ v, T v = heatAverage (heatParameterPartial s G v) z) := by
      intro z
      by_cases hz : z ∈ Icc 0 R ×ˢ s
      · obtain ⟨T, hT⟩ := (hS.2.2 z hz).1
        exact ⟨T, fun _ => hT⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose Dz hDz using hDex
    set B : ℝ × E → ℝ := fun z ↦ heatAverage (heatFieldLaplacian G) z / 2 with hBdef
    have hBc : ContinuousOn B (Icc 0 R ×ˢ s) :=
      (hSl hGEM hRID hHT V E s R hconv hint hR _ hJ2).1.div_const 2
    have hpd := hPD E s 0 R (heatAverage G) Dz B
      (fun z hz => (hDz z hz).1)
      (fun z hz => (hS.2.2 z hz).2) hBc

    set L : ℝ × E → (ℝ × E) →L[ℝ] ℝ := fun z ↦
      ((1 : ℝ →L[ℝ] ℝ).smulRight (B z)).coprod (Dz z) with hLdef
    have hfd : ∀ z ∈ Icc 0 R ×ˢ s, HasFDerivWithinAt (heatAverage G) (L z) (Icc 0 R ×ˢ s) z :=
      fun z hz => hpd z hz
    have hfderiv : ∀ z ∈ Icc 0 R ×ˢ s, fderivWithin ℝ (heatAverage G) (Icc 0 R ×ˢ s) z = L z :=
      fun z hz => (hfd z hz).fderivWithin (hD z hz)
    have hLapp : ∀ (z : ℝ × E) (w : ℝ × E), L z w = w.1 * B z + Dz z w.2 := by
      intro z w
      simp [hLdef, ContinuousLinearMap.coprod_apply]

    let b := Module.finBasis ℝ (ℝ × E)
    have hcomp : ∀ i, Good n (Icc 0 R ×ˢ s) (fun z ↦ (b i).1 * B z +
        heatAverage (heatParameterPartial s G (b i).2) z) := by
      intro i
      refine good_add hD (good_smul _ hD ?_) (ih _ (hJ1 (b i).2))

      refine good_congr (g := fun z ↦ (1 / 2 : ℝ) * heatAverage (heatFieldLaplacian G) z)
        (fun z _ => ?_) (good_smul _ hD (ih _ hJ2))
      simp only [hBdef]; ring
    have hcoord : ∀ i, Good n (Icc 0 R ×ˢ s) (fun z ↦ L z (b i)) := by
      intro i
      refine good_congr (g := fun z ↦ (b i).1 * B z +
          heatAverage (heatParameterPartial s G (b i).2) z) (fun z hz => ?_) (hcomp i)
      rw [hLapp, (hDz z hz).2]
    have hsum : Good n (Icc 0 R ×ˢ s) (fun z ↦ ∑ i, L z (b i) •
        (b.coord i).toContinuousLinearMap) := by
      refine good_sum Finset.univ hD (fun i => ?_)
      have := good_comp ((1 : ℝ →L[ℝ] ℝ).smulRight (b.coord i).toContinuousLinearMap) hD (hcoord i)
      refine good_congr (g := fun z ↦ (1 : ℝ →L[ℝ] ℝ).smulRight
          (b.coord i).toContinuousLinearMap (L z (b i))) (fun z _ => ?_) this
      rfl
    have hLgood : Good n (Icc 0 R ×ˢ s) L := by
      refine good_congr (g := fun z ↦ ∑ i, L z (b i) • (b.coord i).toContinuousLinearMap)
        (fun z _ => ?_) hsum
      exact clm_eq_sum b (L z)
    have hfdGood : Good n (Icc 0 R ×ˢ s) (fderivWithin ℝ (heatAverage G) (Icc 0 R ×ˢ s)) :=
      good_congr (h := fderivWithin ℝ (heatAverage G) (Icc 0 R ×ˢ s)) (g := L) hfderiv hLgood
    refine ⟨?_, ?_⟩
    · refine (contDiffOn_succ_iff_fderivWithin hD).2 ⟨?_, ?_, hfdGood.1⟩
      · exact fun z hz => (hfd z hz).differentiableWithinAt
      · intro h; exact absurd h (by simp)
    · obtain ⟨C, hC⟩ := hfdGood.2
      refine ⟨C, fun z hz => ?_⟩
      rw [← norm_iteratedFDerivWithin_fderivWithin hD hz]
      exact hC z hz

end Main

end SpinGlass.W.GK011

open SpinGlass.W.GK011 in
theorem SpinGlass.W.GK011.main : SpinGlass.BP.GK.HeatAverageSmooth := by
  intro hFJC hSl hGEM hRID hPD hHT V E _ _ _ _ s R hconv hint hR F hF
  refine ⟨contDiffOn_infty.2 fun n => (heat_jets_good s R hconv hint hR hFJC hSl hGEM hRID hPD hHT
    n F hF).1, ?_⟩
  intro n
  exact (heat_jets_good s R hconv hint hR hFJC hSl hGEM hRID hPD hHT n F hF).2
