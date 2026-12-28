-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK034

open Set Filter
open scoped ContDiff Classical ENat
open SpinGlass.BP SpinGlass.BP.GK SpinGlass.BP.GRID0

noncomputable section

theorem mix_self_zero (ν : OrderParameter) : GRID0.mix ν ν 0 = ν := by
  unfold GRID0.mix
  apply Subtype.ext
  simp

theorem trial_mix_zero {V : Type} (p : GRID0.Trial V) :
    ({ p with law := GRID0.mix p.law p.law 0 } : GRID0.Trial V) = p := by
  rw [mix_self_zero]

def fieldDirection {V : Type} [Fintype V] (i : V) : ℝ × Coefficients V :=
  (0, (0, Pi.single i 1))

theorem coordinatePartial_eq_fderivWithin {V : Type} [Fintype V] {l u : ℝ}
    (G : ℝ × Coefficients V → ℝ) (hG : DifferentiableOn ℝ G (Icc l u ×ˢ univ))
    (r : ℝ) (hr : r ∈ Icc l u) (b : Bond V → ℝ) (x : V → ℝ) (i : V) :
    coordinatePartial (fun y ↦ G (r, (b, y))) x i =
      fderivWithin ℝ G (Icc l u ×ˢ univ) (r, (b, x)) (fieldDirection i) := by
  have hz : (r, (b, x)) ∈ Icc l u ×ˢ (univ : Set (Coefficients V)) := ⟨hr, mem_univ _⟩
  have hF : HasFDerivWithinAt G (fderivWithin ℝ G (Icc l u ×ˢ univ) (r, (b, x)))
      (Icc l u ×ˢ univ) (r, (b, x)) := (hG _ hz).hasFDerivWithinAt
  have hpt : (fun t : ℝ ↦ (r, (b, Function.update x i t))) (x i) = (r, (b, x)) := by
    simp
  have hF' : HasFDerivWithinAt G (fderivWithin ℝ G (Icc l u ×ˢ univ) (r, (b, x)))
      (Icc l u ×ˢ univ) ((fun t : ℝ ↦ (r, (b, Function.update x i t))) (x i)) := by
    rw [hpt]
    exact hF
  have hline : HasDerivAt (fun t : ℝ ↦ (r, (b, Function.update x i t)))
      ((0 : ℝ), ((0 : Bond V → ℝ), (Pi.single i (1 : ℝ) : V → ℝ))) (x i) :=
    HasDerivAt.prodMk (hasDerivAt_const (x i) r)
      (HasDerivAt.prodMk (hasDerivAt_const (x i) b) (hasDerivAt_update x i (x i)))
  have hmaps : MapsTo (fun t : ℝ ↦ (r, (b, Function.update x i t))) univ
      (Icc l u ×ˢ univ) := fun _ _ ↦ ⟨hr, mem_univ _⟩
  have key := hF'.comp_hasDerivWithinAt (x i) hline.hasDerivWithinAt hmaps
  have hderiv := (key.hasDerivAt Filter.univ_mem).deriv
  unfold coordinatePartial
  exact hderiv

theorem contDiffOn_fderivWithin_dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {G : E → ℝ} (hG : ContDiffOn ℝ 2 G S) (v : E) :
    ContDiffOn ℝ 1 (fun z ↦ fderivWithin ℝ G S z v) S :=
  (hG.fderivWithin hS (by norm_num)).clm_apply contDiffOn_const

theorem cell_jets_continuousOn {V : Type} [Fintype V] {l u : ℝ} (hlu : l < u)
    (p : GRID0.Trial V) (hreg : CellMixtureRegularity p p.law l u) :
    ContinuousOn (fun z : ℝ × Coefficients V ↦
      (p.potential z.2.1 z.1 z.2.2, p.magnetization z.2.1 z.1 z.2.2, p.hessian z.2.1 z.1 z.2.2))
      (Icc l u ×ˢ univ) := by
  unfold CellMixtureRegularity BoundedPositiveDerivativesOn at hreg
  obtain ⟨hF, -⟩ := hreg
  have hS : UniqueDiffOn ℝ (Icc l u ×ˢ (univ : Set (Coefficients V))) :=
    (uniqueDiffOn_Icc hlu).prod uniqueDiffOn_univ

  have hmapSmooth : ContDiff ℝ ∞ (fun w : ℝ × Coefficients V ↦ (w.1, ((0 : ℝ), w.2))) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hmapsTo : MapsTo (fun w : ℝ × Coefficients V ↦ (w.1, ((0 : ℝ), w.2)))
      (Icc l u ×ˢ univ) (Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    fun w hw ↦ ⟨hw.1, ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩⟩
  have hG2 : ContDiffOn ℝ 2 (fun w : ℝ × Coefficients V ↦
      p.potential w.2.1 w.1 w.2.2) (Icc l u ×ˢ univ) := by
    have hcomp := (hF.comp hmapSmooth.contDiffOn hmapsTo).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by norm_num)
    refine hcomp.congr ?_
    intro w _
    show p.potential w.2.1 w.1 w.2.2 =
      ({ p with law := GRID0.mix p.law p.law 0 } : GRID0.Trial V).potential w.2.1 w.1 w.2.2
    rw [trial_mix_zero]
  have hDiff : DifferentiableOn ℝ (fun w : ℝ × Coefficients V ↦ p.potential w.2.1 w.1 w.2.2)
      (Icc l u ×ˢ univ) := hG2.differentiableOn (by norm_num)

  have hD : ∀ v : ℝ × Coefficients V, ContDiffOn ℝ 1
      (fun z : ℝ × Coefficients V ↦ fderivWithin ℝ
        (fun w : ℝ × Coefficients V ↦ p.potential w.2.1 w.1 w.2.2) (Icc l u ×ˢ univ) z v)
      (Icc l u ×ˢ univ) := fun v ↦ contDiffOn_fderivWithin_dir hS hG2 v
  have hDiffD : ∀ i : V, DifferentiableOn ℝ
      (fun z : ℝ × Coefficients V ↦ fderivWithin ℝ
        (fun w : ℝ × Coefficients V ↦ p.potential w.2.1 w.1 w.2.2) (Icc l u ×ˢ univ) z
          (fieldDirection i))
      (Icc l u ×ˢ univ) := fun i ↦ (hD (fieldDirection i)).differentiableOn (by norm_num)

  have hmag : ∀ z ∈ Icc l u ×ˢ (univ : Set (Coefficients V)),
      p.magnetization z.2.1 z.1 z.2.2 = fun i ↦ fderivWithin ℝ
        (fun w : ℝ × Coefficients V ↦ p.potential w.2.1 w.1 w.2.2) (Icc l u ×ˢ univ) z
          (fieldDirection i) := by
    intro z hz
    funext i
    exact coordinatePartial_eq_fderivWithin _ hDiff z.1 hz.1 z.2.1 z.2.2 i
  have hmagC : ContinuousOn (fun z : ℝ × Coefficients V ↦ p.magnetization z.2.1 z.1 z.2.2)
      (Icc l u ×ˢ univ) := by
    refine ContinuousOn.congr (f := fun z : ℝ × Coefficients V ↦ fun i ↦ fderivWithin ℝ
        (fun w : ℝ × Coefficients V ↦ p.potential w.2.1 w.1 w.2.2) (Icc l u ×ˢ univ) z
          (fieldDirection i)) ?_ hmag
    exact continuousOn_pi.2 fun i ↦ (hDiffD i).continuousOn

  have hhess : ∀ z ∈ Icc l u ×ˢ (univ : Set (Coefficients V)), ∀ i j : V,
      p.hessian z.2.1 z.1 z.2.2 i j = fderivWithin ℝ
        (fun w : ℝ × Coefficients V ↦ fderivWithin ℝ
          (fun w' : ℝ × Coefficients V ↦ p.potential w'.2.1 w'.1 w'.2.2) (Icc l u ×ˢ univ) w
            (fieldDirection i)) (Icc l u ×ˢ univ) z (fieldDirection j) := by
    intro z hz i j
    have hinner : (fun y ↦ coordinatePartial (p.potential z.2.1 z.1) y i) =
        fun y ↦ fderivWithin ℝ
          (fun w : ℝ × Coefficients V ↦ p.potential w.2.1 w.1 w.2.2) (Icc l u ×ˢ univ)
          (z.1, (z.2.1, y)) (fieldDirection i) := by
      funext y
      exact coordinatePartial_eq_fderivWithin _ hDiff z.1 hz.1 z.2.1 y i
    show coordinatePartial (fun y ↦ coordinatePartial (p.potential z.2.1 z.1) y i) z.2.2 j = _
    rw [hinner]
    exact coordinatePartial_eq_fderivWithin _ (hDiffD i) z.1 hz.1 z.2.1 z.2.2 j
  have hhessC : ContinuousOn (fun z : ℝ × Coefficients V ↦ p.hessian z.2.1 z.1 z.2.2)
      (Icc l u ×ˢ univ) := by
    refine ContinuousOn.congr (f := fun z : ℝ × Coefficients V ↦
        (fun i j ↦ fderivWithin ℝ (fun w : ℝ × Coefficients V ↦ fderivWithin ℝ
          (fun w' : ℝ × Coefficients V ↦ p.potential w'.2.1 w'.1 w'.2.2) (Icc l u ×ˢ univ) w
            (fieldDirection i)) (Icc l u ×ˢ univ) z (fieldDirection j) : Matrix V V ℝ)) ?_ ?_
    · refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
      exact ((hD (fieldDirection i)).continuousOn_fderivWithin hS le_rfl).clm_apply
        continuousOn_const
    · intro z hz
      ext i j
      exact hhess z hz i j
  exact hG2.continuousOn.prodMk (hmagC.prodMk hhessC)

theorem le_of_getLast?_eq : ∀ (M : List ℝ) (c : ℝ), M.Pairwise (· < ·) →
    M.getLast? = some c → ∀ r ∈ M, r ≤ c := by
  intro M
  induction M with
  | nil => intro c _ h; simp at h
  | cons x M ih =>
    intro c hM hlast r hr
    cases M with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      simp only [List.mem_singleton] at hr
      linarith
    | cons y M' =>
      rw [List.getLast?_cons_cons] at hlast
      have hp := List.pairwise_cons.1 hM
      have hxy : x < y := hp.1 y (by simp)
      rcases List.mem_cons.1 hr with rfl | hr'
      · exact le_trans hxy.le (ih c hp.2 hlast y (by simp))
      · exact ih c hp.2 hlast r hr'

theorem chain_continuousOn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ℝ × X → Y) :
    ∀ (M : List ℝ) (a c : ℝ), M.Pairwise (· < ·) → M.head? = some a → a < c → c ∈ M →
      (∀ r ∈ M, r ≤ c) →
      (∀ l u : ℝ, a ≤ l → l < u → u ≤ c → (∀ r ∈ M, r ∉ Ioo l u) →
        ContinuousOn f (Icc l u ×ˢ univ)) →
      ContinuousOn f (Icc a c ×ˢ univ) := by
  intro M
  induction M with
  | nil => intro a c _ h; simp at h
  | cons x M ih =>
    intro a c hM hhead hac hcmem hle hcell
    have hxa : x = a := by simpa using hhead
    subst hxa
    cases M with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcmem
      linarith
    | cons y M' =>
      have hp := List.pairwise_cons.1 hM
      have hxy : x < y := hp.1 y (by simp)
      have hyc : y ≤ c := hle y (by simp)
      have hsep : ∀ r ∈ x :: y :: M', r ∉ Ioo x y := by
        intro r hr hio
        rcases List.mem_cons.1 hr with rfl | hr'
        · exact lt_irrefl _ hio.1
        rcases List.mem_cons.1 hr' with rfl | hr''
        · exact lt_irrefl _ hio.2
        exact absurd hio.2 (not_lt.2 ((List.pairwise_cons.1 hp.2).1 r hr'').le)
      have hcell1 : ContinuousOn f (Icc x y ×ˢ univ) :=
        hcell x y le_rfl hxy hyc (fun r hr ↦ hsep r hr)
      rcases eq_or_lt_of_le hyc with hyc' | hyc'
      · rw [← hyc']
        exact hcell1
      · have hcmem' : c ∈ y :: M' := by
          rcases List.mem_cons.1 hcmem with h | h
          · exact absurd h (ne_of_gt hac)
          · exact h
        have hcell2 : ContinuousOn f (Icc y c ×ˢ univ) := by
          refine ih y c hp.2 rfl hyc' hcmem' (fun r hr ↦ hle r (List.mem_cons_of_mem _ hr)) ?_
          intro l u hyl hlu huc hnon
          refine hcell l u (le_trans hxy.le hyl) hlu huc ?_
          intro r hr hio
          rcases List.mem_cons.1 hr with rfl | hr'
          · exact absurd hio.1 (not_lt.2 (le_trans hxy.le hyl))
          · exact hnon r hr' hio
        have hU := ContinuousOn.union_of_isClosed hcell1 hcell2
          (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
        have hset : Icc x c ×ˢ (univ : Set X) = (Icc x y ×ˢ univ) ∪ (Icc y c ×ˢ univ) := by
          rw [← Set.union_prod, Icc_union_Icc_eq_Icc hxy.le hyc]
        rw [hset]
        exact hU

theorem main : SpinGlass.BP.GK.SpatialJetContinuity := by
  intro V _ p hp hcells
  obtain ⟨-, -, hgrid⟩ := hp
  obtain ⟨hhead, hlast, hpair, -⟩ := hgrid
  have hle : ∀ r ∈ p.levels, r ≤ 1 := le_of_getLast?_eq _ 1 hpair hlast
  have hmem1 : (1 : ℝ) ∈ p.levels := by
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hlast
    rw [hys]
    simp
  refine chain_continuousOn _ p.levels 0 1 hpair hhead (by norm_num) hmem1 hle ?_
  intro l u h0 hlu hu hnon
  have hc : p.IsCell l u := by
    unfold GRID0.Trial.IsCell
    exact ⟨h0, hlu, hu, hnon⟩
  exact cell_jets_continuousOn hlu p (hcells l u hc)

end

end SpinGlass.W.GK034
