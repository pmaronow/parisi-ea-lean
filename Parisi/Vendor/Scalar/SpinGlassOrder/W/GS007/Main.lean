-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS007

open SpinGlass.BP.GRID0 SpinGlass.BP.GS MeasureTheory Set
open scoped BigOperators Classical ContDiff

noncomputable section

section Generic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma abs_apply_le_of_norm_le' {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    {m : Fin n → E} (hm : ∀ j, ‖m j‖ ≤ 1) {B : ℝ} (hM : ‖M‖ ≤ B) : |M m| ≤ B := by
  have h1 : ‖M m‖ ≤ ‖M‖ * ∏ j, ‖m j‖ := M.le_opNorm m
  have h2 : ∏ j, ‖m j‖ ≤ 1 := Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hm j)
  have h0 : 0 ≤ ‖M‖ := norm_nonneg M
  have h3 : ‖M‖ * ∏ j, ‖m j‖ ≤ B :=
    calc ‖M‖ * ∏ j, ‖m j‖ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left h2 h0
      _ = ‖M‖ := mul_one _
      _ ≤ B := hM
  rw [← Real.norm_eq_abs]
  exact h1.trans h3

lemma fderivWithin_iteratedFDerivWithin_cons {U : E → ℝ} {D : Set E}
    (hU : ContDiffOn ℝ ∞ U D) (hD : UniqueDiffOn ℝ D) {n : ℕ} (m : Fin n → E) {z : E}
    (hz : z ∈ D) (w : E) :
    fderivWithin ℝ (fun y ↦ iteratedFDerivWithin ℝ n U D y m) D z w =
      iteratedFDerivWithin ℝ (n + 1) U D z (Fin.cons w m) := by
  have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ n U D) D z :=
    hU.differentiableOn_iteratedFDerivWithin (by exact_mod_cast ENat.natCast_lt_top n) hD z hz
  have hA : HasFDerivWithinAt (fun y ↦ iteratedFDerivWithin ℝ n U D y m)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ m).comp
        (fderivWithin ℝ (iteratedFDerivWithin ℝ n U D) D z)) D z :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ m).hasFDerivAt.comp_hasFDerivWithinAt
      z hdiff.hasFDerivWithinAt
  rw [hA.fderivWithin (hD z hz), iteratedFDerivWithin_succ_apply_left]
  rfl

lemma hasDerivWithinAt_comp_of_mapsTo {D : Set E} {Ψ : E → ℝ} (hΨ : DifferentiableOn ℝ Ψ D)
    {S : Set ℝ} {γ : ℝ → E} {γ' : E} {s0 : ℝ} (hγ : HasDerivWithinAt γ γ' S s0)
    (hmaps : MapsTo γ S D) (hs0 : s0 ∈ S) :
    HasDerivWithinAt (fun s ↦ Ψ (γ s)) (fderivWithin ℝ Ψ D (γ s0) γ') S s0 :=
  ((hΨ _ (hmaps hs0)).hasFDerivWithinAt).comp_hasDerivWithinAt s0 hγ hmaps

end Generic

abbrev Dom (V : Type) (l u : ℝ) : Set (ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) :=
  Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))

def eTime (V : Type) [Fintype V] : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) := (1, 0, (0, 0))

def eTheta (V : Type) [Fintype V] : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) := (0, 1, (0, 0))

def eSpace (V : Type) [Fintype V] (i : V) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) :=
  (0, 0, (0, Pi.single i (1 : ℝ)))

def Phi {V : Type} [Fintype V] (U : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) → ℝ) (l u : ℝ)
    (z : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) : ℝ :=
  fderivWithin ℝ U (Dom V l u) z (eTheta V)

def massDir {V : Type} [Fintype V] (U : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) → ℝ)
    (b : Bond V → ℝ) (r : ℝ) (x : V → ℝ) : ℝ :=
  derivWithin (fun θ ↦ U (r, θ, (b, x))) (Icc (0 : ℝ) 1) 0

lemma norm_eTheta_le (V : Type) [Fintype V] : ‖eTheta V‖ ≤ 1 := by
  simp [eTheta, Prod.norm_def]

lemma norm_eTime_le (V : Type) [Fintype V] : ‖eTime V‖ ≤ 1 := by
  simp [eTime, Prod.norm_def]

lemma norm_eSpace_le (V : Type) [Fintype V] (i : V) : ‖eSpace V i‖ ≤ 1 := by
  simp only [eSpace, Prod.norm_def, norm_zero, zero_le_one, max_le_iff]
  simp [Pi.norm_single]

end

variable {V : Type} [Fintype V] {l u : ℝ}

omit [Fintype V] in
lemma uniqueDiffOn_dom (hl : l < u) : UniqueDiffOn ℝ (Dom V l u) :=
  (uniqueDiffOn_Icc hl).prod (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ)

omit [Fintype V] in
lemma mem_dom {r θ : ℝ} {w : (Bond V → ℝ) × (V → ℝ)} (hr : r ∈ Icc l u) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ((r, θ, w) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) ∈ Dom V l u :=
  ⟨hr, hθ, mem_univ _⟩

lemma zero_mem_unit : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

lemma hasDerivAt_update_coord {V : Type} [Fintype V] (x : V → ℝ) (i : V) :
    HasDerivAt (fun a : ℝ ↦ Function.update x i a) (Pi.single i (1 : ℝ)) (x i) := by
  let dir : V → ℝ := Pi.single i (1 : ℝ)
  have hfun : (fun a : ℝ ↦ Function.update x i a) = fun a ↦ x + (a - x i) • dir := by
    funext a j
    by_cases hij : j = i
    · subst j
      simp [dir]
    · simp [dir, Function.update_of_ne hij, Pi.single_eq_of_ne hij]
  rw [hfun]
  simpa [dir] using ((((hasDerivAt_id (x i)).sub_const (x i)).smul_const dir).const_add x)

lemma vec_norm_one (v : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) (hv : ‖v‖ ≤ 1) :
    ∀ j : Fin 1, ‖(![v] : Fin 1 → ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) j‖ ≤ 1 := by
  intro j; fin_cases j; simpa using hv

lemma vec_norm_two (v w : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∀ j : Fin 2, ‖(![v, w] : Fin 2 → ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) j‖ ≤ 1 := by
  intro j; fin_cases j <;> simpa using ‹_›

lemma vec_norm_three (v w z : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) :
    ∀ j : Fin 3, ‖(![v, w, z] : Fin 3 → ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) j‖ ≤ 1 := by
  intro j; fin_cases j <;> simp [hv, hw, hz]

theorem core (hl : l < u) {U : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) → ℝ}
    (hU : ContDiffOn ℝ ∞ U (Dom V l u))
    (hB : ∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ z ∈ Dom V l u, ‖iteratedFDerivWithin ℝ n U (Dom V l u) z‖ ≤ C) :
    (∀ b : Bond V → ℝ, IsTransitionTest l u (massDir U b)
        (fun r x ↦ derivWithin (fun s ↦ massDir U b s x) (Icc l u) r)) ∧
    (∀ r ∈ Icc l u, Continuous (fun z : (Bond V → ℝ) × (V → ℝ) ↦ massDir U z.1 r z.2)) ∧
    ∃ C : ℝ, ∀ r ∈ Icc l u, ∀ (b : Bond V → ℝ) (x : V → ℝ), ∀ θ ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (fun s ↦ U (r, s, (b, x))) (Icc 0 1) θ ∧
        |derivWithin (fun s ↦ U (r, s, (b, x))) (Icc 0 1) θ| ≤ C := by
  have hD : UniqueDiffOn ℝ (Dom V l u) := uniqueDiffOn_dom hl
  have hB' : ∀ n : ℕ, ∃ C : ℝ, 0 < n → ∀ z ∈ Dom V l u,
      ‖iteratedFDerivWithin ℝ n U (Dom V l u) z‖ ≤ C := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨C, hC⟩ := hB n hn
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose Cn hCn using hB'
  have hbound : ∀ (n : ℕ) (m : Fin n → ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))), 0 < n →
      (∀ j, ‖m j‖ ≤ 1) → ∀ z ∈ Dom V l u, |iteratedFDerivWithin ℝ n U (Dom V l u) z m| ≤ Cn n :=
    fun n m hn hm z hz => abs_apply_le_of_norm_le' _ hm (hCn n hn z hz)

  have hFU : ContDiffOn ℝ ∞ (fderivWithin ℝ U (Dom V l u)) (Dom V l u) :=
    hU.fderivWithin hD (by simp)
  have hΦ : ContDiffOn ℝ ∞ (Phi U l u) (Dom V l u) := hFU.clm_apply contDiffOn_const
  have hΦd : DifferentiableOn ℝ (Phi U l u) (Dom V l u) := hΦ.differentiableOn (by simp)
  have hUd : DifferentiableOn ℝ U (Dom V l u) := hU.differentiableOn (by simp)
  have hΦ1 : ∀ z ∈ Dom V l u,
      Phi U l u z = iteratedFDerivWithin ℝ 1 U (Dom V l u) z ![eTheta V] := by
    intro z hz
    rw [iteratedFDerivWithin_one_apply (hD z hz)]
    rfl
  have hI2 : ∀ z ∈ Dom V l u, ∀ w : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)),
      fderivWithin ℝ (Phi U l u) (Dom V l u) z w =
        iteratedFDerivWithin ℝ 2 U (Dom V l u) z ![w, eTheta V] := by
    intro z hz w
    rw [fderivWithin_congr hΦ1 (hΦ1 z hz)]
    exact fderivWithin_iteratedFDerivWithin_cons hU hD _ hz w
  have hΨd : ∀ i : V, DifferentiableOn ℝ
      (fun z ↦ fderivWithin ℝ (Phi U l u) (Dom V l u) z (eSpace V i)) (Dom V l u) := by
    intro i
    have hF2 : ContDiffOn ℝ ∞ (fderivWithin ℝ (Phi U l u) (Dom V l u)) (Dom V l u) :=
      hΦ.fderivWithin hD (by simp)
    exact ((hF2.clm_apply contDiffOn_const).differentiableOn (by simp))
  have hI4 : ∀ i : V, ∀ z ∈ Dom V l u, ∀ w : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)),
      fderivWithin ℝ (fun y ↦ fderivWithin ℝ (Phi U l u) (Dom V l u) y (eSpace V i))
          (Dom V l u) z w =
        iteratedFDerivWithin ℝ 3 U (Dom V l u) z ![w, eSpace V i, eTheta V] := by
    intro i z hz w
    have hcongr : ∀ y ∈ Dom V l u, fderivWithin ℝ (Phi U l u) (Dom V l u) y (eSpace V i) =
        iteratedFDerivWithin ℝ 2 U (Dom V l u) y ![eSpace V i, eTheta V] :=
      fun y hy => hI2 y hy _
    rw [fderivWithin_congr hcongr (hcongr z hz)]
    exact fderivWithin_iteratedFDerivWithin_cons hU hD _ hz w

  have hcoord : ∀ (Ψ : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) → ℝ) (r : ℝ), r ∈ Icc l u →
      DifferentiableOn ℝ Ψ (Dom V l u) → ∀ (b : Bond V → ℝ) (x : V → ℝ) (i : V),
      coordinatePartial (fun y ↦ Ψ (r, 0, (b, y))) x i =
        fderivWithin ℝ Ψ (Dom V l u) (r, 0, (b, x)) (eSpace V i) := by
    intro Ψ r hr hΨ b x i
    unfold coordinatePartial
    have hγ : HasDerivAt (fun s : ℝ ↦ ((r, 0, (b, Function.update x i s)) :
        ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)))) (eSpace V i) (x i) :=
      HasDerivAt.prodMk (hasDerivAt_const (x i) r) (HasDerivAt.prodMk
        (hasDerivAt_const (x i) (0 : ℝ)) (HasDerivAt.prodMk (hasDerivAt_const (x i) b)
          (hasDerivAt_update_coord x i)))
    have hmaps : MapsTo (fun s : ℝ ↦ ((r, 0, (b, Function.update x i s)) :
        ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)))) univ (Dom V l u) :=
      fun s _ => ⟨hr, zero_mem_unit, mem_univ _⟩
    have key := hasDerivWithinAt_comp_of_mapsTo hΨ hγ.hasDerivWithinAt hmaps (mem_univ (x i))
    rw [(hasDerivWithinAt_univ.mp key).deriv]
    simp only [Function.update_eq_self]

  have hmass : ∀ r ∈ Icc l u, ∀ (b : Bond V → ℝ) (x : V → ℝ),
      massDir U b r x = Phi U l u (r, 0, (b, x)) := by
    intro r hr b x
    have hγ : HasDerivWithinAt (fun θ : ℝ ↦ ((r, θ, (b, x)) :
        ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)))) (eTheta V) (Icc (0 : ℝ) 1) 0 :=
      (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) r) (HasDerivAt.prodMk (hasDerivAt_id' (0 : ℝ))
        (hasDerivAt_const (0 : ℝ) (b, x)))).hasDerivWithinAt
    have hmaps : MapsTo (fun θ : ℝ ↦ ((r, θ, (b, x)) :
        ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)))) (Icc (0 : ℝ) 1) (Dom V l u) :=
      fun θ hθ => mem_dom hr hθ
    have key := hasDerivWithinAt_comp_of_mapsTo hUd hγ hmaps zero_mem_unit
    exact key.derivWithin (uniqueDiffOn_Icc_zero_one 0 zero_mem_unit)
  have hfun : ∀ r ∈ Icc l u, ∀ b : Bond V → ℝ,
      massDir U b r = fun x ↦ Phi U l u (r, 0, (b, x)) :=
    fun r hr b => funext (hmass r hr b)

  have hslice : ∀ r ∈ Icc l u, ∀ b : Bond V → ℝ,
      ContDiffOn ℝ ∞ (fun x : V → ℝ ↦ Phi U l u (r, 0, (b, x))) univ := by
    intro r hr b
    have hg : ContDiff ℝ ∞ (fun x : V → ℝ ↦
        ((r, 0, (b, x)) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)))) := by fun_prop
    exact hΦ.comp hg.contDiffOn (fun x _ => ⟨hr, zero_mem_unit, mem_univ _⟩)

  have hcont : ∀ (b : Bond V → ℝ) (n : ℕ) (m : Fin n → ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))),
      ContinuousOn (fun z : ℝ × (V → ℝ) ↦
        iteratedFDerivWithin ℝ n U (Dom V l u) (z.1, 0, (b, z.2)) m) (Icc l u ×ˢ univ) := by
    intro b n m
    have hIter : ContinuousOn (iteratedFDerivWithin ℝ n U (Dom V l u)) (Dom V l u) :=
      hU.continuousOn_iteratedFDerivWithin (by simp) hD
    have hg : Continuous (fun z : ℝ × (V → ℝ) ↦
        ((z.1, 0, (b, z.2)) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)))) := by fun_prop
    have hmaps : MapsTo (fun z : ℝ × (V → ℝ) ↦
        ((z.1, 0, (b, z.2)) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)))) (Icc l u ×ˢ univ) (Dom V l u) :=
      fun z hz => mem_dom hz.1 zero_mem_unit
    exact (continuous_eval_const m).comp_continuousOn (hIter.comp hg.continuousOn hmaps)
  have hpt : ∀ r ∈ Icc l u, ∀ (b : Bond V → ℝ) (x : V → ℝ),
      ((r, 0, (b, x)) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) ∈ Dom V l u :=
    fun r hr b x => mem_dom hr zero_mem_unit

  have hdt : ∀ r ∈ Icc l u, ∀ (b : Bond V → ℝ) (x : V → ℝ),
      HasDerivWithinAt (fun t ↦ massDir U b t x)
        (fderivWithin ℝ (Phi U l u) (Dom V l u) (r, 0, (b, x)) (eTime V)) (Icc l u) r := by
    intro r hr b x
    have hγ : HasDerivWithinAt (fun t : ℝ ↦ ((t, 0, (b, x)) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))))
        (eTime V) (Icc l u) r :=
      (HasDerivAt.prodMk (hasDerivAt_id' r) (HasDerivAt.prodMk (hasDerivAt_const r (0 : ℝ))
        (hasDerivAt_const r (b, x)))).hasDerivWithinAt
    have hmaps : MapsTo (fun t : ℝ ↦ ((t, 0, (b, x)) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))))
        (Icc l u) (Dom V l u) :=
      fun t ht => ⟨ht, zero_mem_unit, mem_univ _⟩
    have key := hasDerivWithinAt_comp_of_mapsTo hΦd hγ hmaps hr
    exact key.congr (fun t ht => hmass t ht b x) (hmass r hr b x)
  have hdtEq : ∀ r ∈ Icc l u, ∀ (b : Bond V → ℝ) (x : V → ℝ),
      derivWithin (fun s ↦ massDir U b s x) (Icc l u) r =
        iteratedFDerivWithin ℝ 2 U (Dom V l u) (r, 0, (b, x)) ![eTime V, eTheta V] := by
    intro r hr b x
    rw [(hdt r hr b x).derivWithin (uniqueDiffOn_Icc hl r hr), hI2 _ (hpt r hr b x) (eTime V)]

  have hfh : ∀ r ∈ Icc l u, ∀ (b : Bond V → ℝ) (x : V → ℝ) (i j : V),
      fieldHessian (massDir U b r) x i j =
        iteratedFDerivWithin ℝ 3 U (Dom V l u) (r, 0, (b, x)) ![eSpace V j, eSpace V i, eTheta V] := by
    intro r hr b x i j
    have hinner : (fun y ↦ coordinatePartial (massDir U b r) y i) =
        fun y ↦ (fun z ↦ fderivWithin ℝ (Phi U l u) (Dom V l u) z (eSpace V i)) (r, 0, (b, y)) := by
      funext y
      rw [hfun r hr b]
      exact hcoord (Phi U l u) r hr hΦd b y i
    unfold fieldHessian
    rw [hinner]
    exact (hcoord _ r hr (hΨd i) b x j).trans (hI4 i (r, 0, (b, x)) (hpt r hr b x) (eSpace V j))
  have hcpEq : ∀ r ∈ Icc l u, ∀ (b : Bond V → ℝ) (x : V → ℝ) (i : V),
      coordinatePartial (massDir U b r) x i =
        iteratedFDerivWithin ℝ 2 U (Dom V l u) (r, 0, (b, x)) ![eSpace V i, eTheta V] := by
    intro r hr b x i
    rw [hfun r hr b, hcoord (Phi U l u) r hr hΦd b x i]
    exact hI2 _ (hpt r hr b x) (eSpace V i)

  have hIT : ∀ b : Bond V → ℝ, IsTransitionTest l u (massDir U b)
      (fun r x ↦ derivWithin (fun s ↦ massDir U b s x) (Icc l u) r) := by
    intro b
    have hsmooth : ∀ r ∈ Icc l u, ContDiff ℝ 2 (massDir U b r) := by
      intro r hr
      have e : massDir U b r = fun x ↦ Phi U l u (r, 0, (b, x)) := hfun r hr b
      rw [e]
      exact (contDiffOn_univ.mp (hslice r hr b)).of_le (by simp)
    have hdiffdt : ∀ r ∈ Icc l u, ∀ x, HasDerivWithinAt (fun t ↦ massDir U b t x)
        (derivWithin (fun s ↦ massDir U b s x) (Icc l u) r) (Icc l u) r := fun r hr x =>
      (hdt r hr b x).differentiableWithinAt.hasDerivWithinAt
    have hc1 : ContinuousOn (fun z : ℝ × (V → ℝ) ↦ massDir U b z.1 z.2) (Icc l u ×ˢ univ) :=
      (hcont b 1 ![eTheta V]).congr (fun z hz => by
        rw [hmass z.1 hz.1 b z.2]; exact hΦ1 _ (hpt z.1 hz.1 b z.2))
    have hc2 : ContinuousOn (fun z : ℝ × (V → ℝ) ↦
        derivWithin (fun s ↦ massDir U b s z.2) (Icc l u) z.1) (Icc l u ×ˢ univ) :=
      (hcont b 2 ![eTime V, eTheta V]).congr (fun z hz => hdtEq z.1 hz.1 b z.2)
    have hc3 : ContinuousOn (fun z : ℝ × (V → ℝ) ↦ coordinatePartial (massDir U b z.1) z.2)
        (Icc l u ×ˢ univ) :=
      continuousOn_pi.2 fun i => (hcont b 2 ![eSpace V i, eTheta V]).congr
        (fun z hz => hcpEq z.1 hz.1 b z.2 i)
    have hc4 : ContinuousOn (fun z : ℝ × (V → ℝ) ↦ fieldHessian (massDir U b z.1) z.2)
        (Icc l u ×ˢ univ) :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        (hcont b 3 ![eSpace V j, eSpace V i, eTheta V]).congr
          (fun z hz => hfh z.1 hz.1 b z.2 i j)
    refine ⟨fun r hr => ⟨hsmooth r hr, fun x => hdiffdt r hr x⟩, hc1.prodMk (hc2.prodMk
      (hc3.prodMk hc4)), ?_⟩
    refine ⟨|Cn 1| + |Cn 2| + |Cn 3|, fun r hr x => ?_⟩
    have a1 := le_abs_self (Cn 1)
    have a2 := le_abs_self (Cn 2)
    have a3 := le_abs_self (Cn 3)
    have b1 := abs_nonneg (Cn 1)
    have b2 := abs_nonneg (Cn 2)
    have b3 := abs_nonneg (Cn 3)
    have h1 : |massDir U b r x| ≤ Cn 1 := by
      rw [hmass r hr b x, hΦ1 _ (hpt r hr b x)]
      exact hbound 1 _ (by norm_num) (vec_norm_one _ (norm_eTheta_le V)) _ (hpt r hr b x)
    have h2 : |derivWithin (fun s ↦ massDir U b s x) (Icc l u) r| ≤ Cn 2 := by
      rw [hdtEq r hr b x]
      exact hbound 2 _ (by norm_num)
        (vec_norm_two _ _ (norm_eTime_le V) (norm_eTheta_le V)) _ (hpt r hr b x)
    have h3 : ∀ i, |coordinatePartial (massDir U b r) x i| ≤ Cn 2 := fun i => by
      rw [hcpEq r hr b x i]
      exact hbound 2 _ (by norm_num)
        (vec_norm_two _ _ (norm_eSpace_le V i) (norm_eTheta_le V)) _ (hpt r hr b x)
    have h4 : ∀ i j, |fieldHessian (massDir U b r) x i j| ≤ Cn 3 := fun i j => by
      rw [hfh r hr b x i j]
      exact hbound 3 _ (by norm_num)
        (vec_norm_three _ _ _ (norm_eSpace_le V j) (norm_eSpace_le V i) (norm_eTheta_le V))
        _ (hpt r hr b x)
    exact ⟨le_trans h1 (by linarith), le_trans h2 (by linarith),
      fun i => le_trans (h3 i) (by linarith), fun i j => le_trans (h4 i j) (by linarith)⟩

  have hcont2 : ∀ r ∈ Icc l u, Continuous (fun z : (Bond V → ℝ) × (V → ℝ) ↦ massDir U z.1 r z.2) := by
    intro r hr
    have hg : Continuous (fun z : (Bond V → ℝ) × (V → ℝ) ↦
        ((r, 0, z) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)))) := by fun_prop
    have hmaps : MapsTo (fun z : (Bond V → ℝ) × (V → ℝ) ↦
        ((r, 0, z) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)))) univ (Dom V l u) :=
      fun z _ => mem_dom hr zero_mem_unit
    have hc : ContinuousOn (fun z : (Bond V → ℝ) × (V → ℝ) ↦ Phi U l u (r, 0, z)) univ :=
      hΦ.continuousOn.comp hg.continuousOn hmaps
    have e : (fun z : (Bond V → ℝ) × (V → ℝ) ↦ massDir U z.1 r z.2) =
        fun z ↦ Phi U l u (r, 0, z) := by
      funext z
      exact hmass r hr z.1 z.2
    rw [e]
    exact continuousOn_univ.mp hc
  refine ⟨hIT, fun r hr => hcont2 r hr, ?_⟩
  refine ⟨|Cn 1|, fun r hr b x θ hθ => ?_⟩
  have hγ : HasDerivWithinAt (fun s : ℝ ↦ ((r, s, (b, x)) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))))
      (eTheta V) (Icc (0 : ℝ) 1) θ :=
    (HasDerivAt.prodMk (hasDerivAt_const θ r) (HasDerivAt.prodMk (hasDerivAt_id' θ)
      (hasDerivAt_const θ (b, x)))).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ ↦ ((r, s, (b, x)) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))))
      (Icc (0 : ℝ) 1) (Dom V l u) :=
    fun s hs => mem_dom hr hs
  have key := hasDerivWithinAt_comp_of_mapsTo hUd hγ hmaps hθ
  refine ⟨key.differentiableWithinAt, ?_⟩
  rw [key.derivWithin (uniqueDiffOn_Icc_zero_one θ hθ)]
  have hv : fderivWithin ℝ U (Dom V l u) (r, θ, (b, x)) (eTheta V) =
      iteratedFDerivWithin ℝ 1 U (Dom V l u) (r, θ, (b, x)) ![eTheta V] :=
    hΦ1 _ (mem_dom hr hθ)
  rw [hv]
  exact le_trans (hbound 1 _ (by norm_num) (vec_norm_one _ (norm_eTheta_le V)) _
    (mem_dom hr hθ)) (le_abs_self _)

theorem main : SpinGlass.BP.GS.MassDirectionRegularity := by
  intro hK V _ p hp η hη l u hcell
  have hl : l < u := hcell.2.1
  obtain ⟨-, -, hV⟩ := hK
  obtain ⟨hS, hB⟩ := (hV V p hp).2.2.2.2.2.2.1 η hη l u hcell
  exact core hl (U := fun z : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) ↦
    ({p with law := mix p.law η z.2.1} : Trial V).potential z.2.2.1 z.1 z.2.2.2) hS hB

end SpinGlass.W.GS007
