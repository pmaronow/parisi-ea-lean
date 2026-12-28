-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK032

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology Classical Pointwise

noncomputable section

open SpinGlass SpinGlass.BP SpinGlass.BP.GK

section Affine

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem bpd_affine (G : Y → ℝ) (t : Set Y) (ht : Convex ℝ t) (hint : (interior t).Nonempty)
    (hG : BoundedPositiveDerivativesOn t G) (c0 : Y) (L : X →L[ℝ] Y) (s : Set X)
    (hs : UniqueDiffOn ℝ s) (hsT : ∀ x, x ∈ s ↔ c0 + L x ∈ t) :
    BoundedPositiveDerivativesOn s (fun x ↦ G (c0 + L x)) := by
  set T : Set Y := (fun y ↦ c0 + y) ⁻¹' t with hTdef
  have hTconv : Convex ℝ T := by
    have hfun : (fun y ↦ c0 + y) = (fun y ↦ y + c0) := funext fun y => add_comm c0 y
    rw [hTdef, hfun]
    exact ht.translate_preimage_left c0
  have hTint : (interior T).Nonempty := by
    have hh : interior T = (Homeomorph.addLeft c0) ⁻¹' interior t :=
      ((Homeomorph.addLeft c0).preimage_interior t).symm
    obtain ⟨y, hy⟩ := hint
    refine ⟨y - c0, ?_⟩
    rw [hh]
    simpa using hy
  have hTu : UniqueDiffOn ℝ T := uniqueDiffOn_convex hTconv hTint
  have hvadd : c0 +ᵥ T = t := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [hTdef, vadd_eq_add] using hz
    · intro hy
      exact ⟨y - c0, by simpa [hTdef] using hy, by simp [vadd_eq_add]⟩
  have hST : L ⁻¹' T = s := by
    ext x
    simp only [mem_preimage, hTdef, hsT x]
  have hH : ContDiffOn ℝ ∞ (fun y ↦ G (c0 + y)) T := by
    refine hG.1.comp (contDiff_const.add contDiff_id).contDiffOn ?_
    intro y hy
    exact hy
  refine ⟨?_, ?_⟩
  · have h := hH.comp_continuousLinearMap L
    rw [hST] at h
    exact h
  · intro n hn
    obtain ⟨C, hC⟩ := hG.2 n hn
    refine ⟨C * ‖L‖ ^ n, fun x hx => ?_⟩
    have hxT : L x ∈ T := by
      have : x ∈ L ⁻¹' T := by rw [hST]; exact hx
      exact this
    have hcomp := L.iteratedFDerivWithin_comp_right hH hTu
      (by rw [hST]; exact hs) hxT (i := n) (by simp)
    rw [hST] at hcomp
    have hfun : (fun z : X ↦ G (c0 + L z)) = (fun y ↦ G (c0 + y)) ∘ L := rfl
    rw [hfun]
    rw [hcomp]
    have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDerivWithin ℝ n (fun y ↦ G (c0 + y)) T (L x)) (fun _ : Fin n ↦ L)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnorm
    have hval : ‖iteratedFDerivWithin ℝ n (fun y ↦ G (c0 + y)) T (L x)‖ ≤ C := by
      rw [iteratedFDerivWithin_comp_add_left n c0 (L x) ]
      rw [hvadd]
      exact hC _ (by
        have : c0 + L x ∈ t := (hsT x).mp hx
        exact this)
    calc _ ≤ ‖iteratedFDerivWithin ℝ n (fun y ↦ G (c0 + y)) T (L x)‖ * ‖L‖ ^ n := hnorm
      _ ≤ C * ‖L‖ ^ n := mul_le_mul_of_nonneg_right hval (by positivity)

theorem bpd_of_global (T : Y → ℝ) (hT : BoundedPositiveDerivativesOn univ T)
    (L : X →L[ℝ] Y) (s : Set X) (hs : UniqueDiffOn ℝ s) :
    BoundedPositiveDerivativesOn s (fun x ↦ T (L x)) := by
  have hC1 : ContDiff ℝ ∞ T := contDiffOn_univ.mp hT.1
  refine ⟨((ContDiff.comp_continuousLinearMap (g := L) hC1)).contDiffOn, ?_⟩
  intro n hn
  obtain ⟨C, hC⟩ := hT.2 n hn
  refine ⟨C * ‖L‖ ^ n, fun x hx => ?_⟩
  have hx' : x ∈ s := hx
  have hsm : (fun z : X ↦ T (L z)) = (fun y ↦ T y) ∘ L := rfl
  rw [hsm, iteratedFDerivWithin_eq_iteratedFDeriv hs
    (((ContDiff.comp_continuousLinearMap (g := L) hC1).contDiffAt (x := x)).of_le (by simp)) hx']
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hC1 x (by simp)]
  have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n T (L x)) (fun _ : Fin n ↦ L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnorm
  have hval : ‖iteratedFDeriv ℝ n T (L x)‖ ≤ C := by
    rw [← iteratedFDerivWithin_univ]
    exact hC _ (mem_univ _)
  calc _ ≤ ‖iteratedFDeriv ℝ n T (L x)‖ * ‖L‖ ^ n := hnorm
    _ ≤ C * ‖L‖ ^ n := mul_le_mul_of_nonneg_right hval (by positivity)

theorem bpd_congr {s : Set X} {f g : X → ℝ} (h : EqOn f g s)
    (hf : BoundedPositiveDerivativesOn s f) : BoundedPositiveDerivativesOn s g := by
  refine ⟨hf.1.congr (fun x hx => (h hx).symm), ?_⟩
  intro n hn
  obtain ⟨C, hC⟩ := hf.2 n hn
  exact ⟨C, fun x hx => by
    rw [← iteratedFDerivWithin_congr h hx n]
    exact hC x hx⟩

end Affine

theorem cumulative_mem (η : OrderParameter) (q : ℝ) : cumulative η q ∈ Icc (0 : ℝ) 1 := by
  unfold cumulative
  refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one ?_⟩
  rw [ENNReal.ofReal_one]
  exact prob_le_one

theorem cumulative_mix (ν η : OrderParameter) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (q : ℝ) :
    cumulative (GRID0.mix ν η θ) q = cumulative ν q + (cumulative η q - cumulative ν q) * θ := by
  have h1 : (0 : ℝ) ≤ 1 - θ := sub_nonneg.mpr hθ.2
  unfold GRID0.mix
  erw [dite_eq_left hθ]
  unfold cumulative
  show ((ENNReal.ofReal (1 - θ) • (ν : Measure (Icc (0 : ℝ) 1)) +
    ENNReal.ofReal θ • (η : Measure (Icc (0 : ℝ) 1))) {x : Icc (0 : ℝ) 1 | (x : ℝ) ≤ q}).toReal = _
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal hθ.1]
  ring

theorem finiteGridValue_cons_cons {V : Type} [Fintype V] (b : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (q r : ℝ) (rest : List ℝ) (x : V → ℝ) :
    finiteGridValue b c ν (q :: r :: rest) x =
      heatTilt (cumulative ν q) (c * (r - q)) (fun y ↦ finiteGridValue b c ν (r :: rest) y) x := by
  unfold heatTilt
  simp only [finiteGridValue]

theorem terminal_bpd (V : Type) [Fintype V]
    (hT : BoundedPositiveDerivativesOn (univ : Set (Coefficients V))
      (fun bx : Coefficients V ↦ Real.log (finitePartition (Sum.elim bx.1 bx.2))))
    (s : Set (ℝ × Coefficients V)) (hs : UniqueDiffOn ℝ s) :
    BoundedPositiveDerivativesOn s
      (fun z : ℝ × Coefficients V ↦ Real.log (finitePartition (Sum.elim z.2.1 z.2.2))) :=
  bpd_of_global _ hT (ContinuousLinearMap.snd ℝ ℝ (Coefficients V)) s hs

theorem nonempty_interior_prod {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {S : Set A} {T : Set B} (hS : (interior S).Nonempty) (hT : (interior T).Nonempty) :
    (interior (S ×ˢ T)).Nonempty := by
  rw [interior_prod_eq]
  exact hS.prod hT

theorem nonempty_interior_Icc_prod {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : Set Z) (hS : (interior S).Nonempty) :
    (interior (Icc (0 : ℝ) 1 ×ˢ S)).Nonempty := by
  rw [interior_prod_eq, interior_Icc]
  exact (nonempty_Ioo.mpr zero_lt_one).prod hS

theorem step_bpd (V : Type) [Fintype V] (c : ℝ) (hc : 0 ≤ c) (ν η : OrderParameter)
    (q r : ℝ) (rest : List ℝ) (hqr : q ≤ r)
    (hTilt : ∀ (V E : Type) [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E], ∀ (s : Set E) (R : ℝ), Convex ℝ s → (interior s).Nonempty →
      0 < R → ∀ (F : E × (V → ℝ) → ℝ), BoundedPositiveDerivativesOn (s ×ˢ univ) F →
      HeatTiltRegularity s R F)
    (ih : BoundedPositiveDerivativesOn (Icc (0 : ℝ) 1 ×ˢ univ)
      (fun z : ℝ × Coefficients V ↦
        finiteGridValue z.2.1 c (GRID0.mix ν η z.1) (r :: rest) z.2.2)) :
    BoundedPositiveDerivativesOn (Icc (0 : ℝ) 1 ×ˢ univ)
      (fun z : ℝ × Coefficients V ↦
        finiteGridValue z.2.1 c (GRID0.mix ν η z.1) (q :: r :: rest) z.2.2) := by

  let L1 : (ℝ × (Bond V → ℝ)) × (V → ℝ) →L[ℝ] ℝ × Coefficients V :=
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ (Bond V → ℝ) (V → ℝ)).toContinuousLinearMap
  have hTconv1 : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Coefficients V))) :=
    (convex_Icc 0 1).prod convex_univ
  have hTint1 : (interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Coefficients V)))).Nonempty :=
    nonempty_interior_Icc_prod _ (by rw [interior_univ]; exact univ_nonempty)
  have hA : BoundedPositiveDerivativesOn
      ((Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) ×ˢ (univ : Set (V → ℝ)))
      (fun w : (ℝ × (Bond V → ℝ)) × (V → ℝ) ↦
        finiteGridValue w.1.2 c (GRID0.mix ν η w.1.1) (r :: rest) w.2) := by
    have hs : UniqueDiffOn ℝ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) ×ˢ
        (univ : Set (V → ℝ))) :=
      (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
    have hAff := bpd_affine _ _ hTconv1 hTint1 ih 0 L1 _ hs (by
      intro w
      simp [L1])
    refine bpd_congr ?_ hAff
    intro w _
    simp [L1]

  have hsE : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) :=
    (convex_Icc 0 1).prod convex_univ
  have hsEint : (interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ)))).Nonempty :=
    nonempty_interior_Icc_prod _ (by rw [interior_univ]; exact univ_nonempty)
  have hc0 : 0 ≤ c * (r - q) := mul_nonneg hc (sub_nonneg.mpr hqr)
  have hRpos : 0 < c * (r - q) + 1 := by linarith
  have hρ : c * (r - q) ∈ Icc (0 : ℝ) (c * (r - q) + 1) := ⟨hc0, by linarith⟩
  have hHT := hTilt V (ℝ × (Bond V → ℝ)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ)))
    (c * (r - q) + 1) hsE hsEint hRpos
    (fun w : (ℝ × (Bond V → ℝ)) × (V → ℝ) ↦
      finiteGridValue w.1.2 c (GRID0.mix ν η w.1.1) (r :: rest) w.2) hA
  unfold HeatTiltRegularity at hHT

  set α : ℝ := cumulative ν q with hα
  set β : ℝ := cumulative η q with hβ
  let θL : (ℝ × Coefficients V) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Coefficients V)
  let bL : (ℝ × Coefficients V) →L[ℝ] (Bond V → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Bond V → ℝ) (V → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Coefficients V))
  let xL : (ℝ × Coefficients V) →L[ℝ] (V → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Bond V → ℝ) (V → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Coefficients V))
  let L2 : (ℝ × Coefficients V) →L[ℝ] (ℝ × ℝ × (ℝ × (Bond V → ℝ)) × (V → ℝ)) :=
    (0 : (ℝ × Coefficients V) →L[ℝ] ℝ).prod
      (((β - α) • θL).prod (((θL.prod bL)).prod xL))
  let c0 : ℝ × ℝ × (ℝ × (Bond V → ℝ)) × (V → ℝ) := (c * (r - q), α, 0, 0)
  have hL2 : ∀ p : ℝ × Coefficients V, c0 + L2 p =
      (c * (r - q), α + (β - α) * p.1, (p.1, p.2.1), p.2.2) := by
    intro p
    simp [c0, L2, θL, bL, xL]
  have hαmem := cumulative_mem ν q
  have hβmem := cumulative_mem η q
  have hconv : ∀ θ ∈ Icc (0 : ℝ) 1, α + (β - α) * θ ∈ Icc (0 : ℝ) 1 := by
    intro θ hθ
    constructor <;> nlinarith [hαmem.1, hαmem.2, hβmem.1, hβmem.2, hθ.1, hθ.2]
  let tB : Set (ℝ × ℝ × (ℝ × (Bond V → ℝ)) × (V → ℝ)) :=
    Icc (0 : ℝ) (c * (r - q) + 1) ×ˢ (Icc (0 : ℝ) 1 ×ˢ
      ((Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) ×ˢ (univ : Set (V → ℝ))))
  have htconv : Convex ℝ tB :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (hsE.prod convex_univ))
  have htint : (interior tB).Nonempty :=
    nonempty_interior_prod (by rw [interior_Icc]; exact nonempty_Ioo.mpr hRpos)
      (nonempty_interior_prod (by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one)
        (nonempty_interior_prod hsEint (by rw [interior_univ]; exact univ_nonempty)))
  have hsT : ∀ p : ℝ × Coefficients V,
      p ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Coefficients V))) ↔ c0 + L2 p ∈ tB := by
    intro p
    rw [hL2 p]
    constructor
    · intro hp
      have hp1 : p.1 ∈ Icc (0 : ℝ) 1 := (Set.mem_prod.mp hp).1
      exact ⟨hρ, hconv p.1 hp1, Set.mem_prod.mpr ⟨Set.mem_prod.mpr ⟨hp1, trivial⟩, trivial⟩⟩
    · intro h
      obtain ⟨_, h2⟩ := Set.mem_prod.mp h
      obtain ⟨_, h3⟩ := Set.mem_prod.mp h2
      obtain ⟨he, _⟩ := Set.mem_prod.mp h3
      exact Set.mem_prod.mpr ⟨(Set.mem_prod.mp he).1, trivial⟩
  have hsU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Coefficients V))) :=
    uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hB := bpd_affine _ tB htconv htint hHT c0 L2 _ hsU hsT
  refine bpd_congr ?_ hB
  intro p hp
  dsimp only
  rw [hL2 p, finiteGridValue_cons_cons, cumulative_mix ν η (Set.mem_prod.mp hp).1 q]

theorem grid_bpd (V : Type) [Fintype V] (c : ℝ) (hc : 0 ≤ c) (ν η : OrderParameter)
    (hT : TerminalPositiveDerivatives)
    (hTilt : ∀ (V E : Type) [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E], ∀ (s : Set E) (R : ℝ), Convex ℝ s → (interior s).Nonempty →
      0 < R → ∀ (F : E × (V → ℝ) → ℝ), BoundedPositiveDerivativesOn (s ×ˢ univ) F →
      HeatTiltRegularity s R F) :
    ∀ levels : List ℝ, levels.Pairwise (· ≤ ·) →
      BoundedPositiveDerivativesOn (Icc (0 : ℝ) 1 ×ˢ univ)
        (fun z : ℝ × Coefficients V ↦ finiteGridValue z.2.1 c (GRID0.mix ν η z.1) levels z.2.2) := by
  have hsU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Coefficients V))) :=
    uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  intro levels
  induction levels with
  | nil =>
    intro _
    exact terminal_bpd V (hT V) _ hsU
  | cons q tail ih =>
    intro hpair
    rcases tail with _ | ⟨r, rest⟩
    · exact terminal_bpd V (hT V) _ hsU
    · exact step_bpd V c hc ν η q r rest ((List.pairwise_cons.mp hpair).1 r (by simp)) hTilt
        (ih (List.pairwise_cons.mp hpair).2)

theorem main : SpinGlass.BP.GK.FixedGridMixtureSmooth := by
  intro hT hTilt V _ c ν η levels hc hlevels
  exact grid_bpd V c hc ν η hT hTilt levels hlevels

end
end SpinGlass.W.GK032

end
