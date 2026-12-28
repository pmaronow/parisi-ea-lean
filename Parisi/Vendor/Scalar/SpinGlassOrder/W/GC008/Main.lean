-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC008

open SpinGlass.BP.GC Set Filter
open scoped ContDiff Classical

noncomputable section

def vec {V : Type} (is : List V) : Fin is.length → ℝ × (V → ℝ) :=
  fun j ↦ (0, Pi.single (is.get j) 1)

theorem vec_cons {V : Type} (i : V) (is : List V) :
    (vec (i :: is) : Fin (is.length + 1) → ℝ × (V → ℝ)) =
      Fin.cons ((0 : ℝ), (Pi.single i (1 : ℝ) : V → ℝ)) (vec is) := by
  funext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [vec]
  · simp [vec]

theorem strip_uniqueDiffOn {V : Type} [Fintype V] {l u : ℝ} (hlu : l < u) :
    UniqueDiffOn ℝ (Icc l u ×ˢ (univ : Set (V → ℝ))) :=
  (uniqueDiffOn_Icc hlu).prod uniqueDiffOn_univ

theorem strip_hasDerivAt_update {V : Type} [Fintype V] (x : V → ℝ) (i : V) :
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

theorem strip_line_hasDerivAt {V : Type} [Fintype V] (r : ℝ) (x : V → ℝ) (i : V) :
    HasDerivAt (fun s : ℝ ↦ ((r, Function.update x i s) : ℝ × (V → ℝ)))
      ((0 : ℝ), (Pi.single i (1 : ℝ) : V → ℝ)) (x i) := by
  let dir : V → ℝ := Pi.single i (1 : ℝ)
  have hfun : (fun s : ℝ ↦ ((r, Function.update x i s) : ℝ × (V → ℝ))) =
      fun a ↦ ((r, x) : ℝ × (V → ℝ)) + (a - x i) • ((0 : ℝ), dir) := by
    funext a
    refine Prod.ext ?_ ?_
    · simp
    · funext j
      by_cases hij : j = i
      · subst j
        simp [dir]
      · simp [dir, Function.update_of_ne hij, Pi.single_eq_of_ne hij]
  rw [hfun]
  simpa using
    (((hasDerivAt_id (x i)).sub_const (x i)).smul_const ((0 : ℝ), dir)).const_add
      ((r, x) : ℝ × (V → ℝ))

theorem jet_coordinate_deriv {V : Type} [Fintype V] {l u : ℝ} (hlu : l < u)
    {F : ℝ × (V → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F (Icc l u ×ˢ univ))
    {r : ℝ} (hr : r ∈ Icc l u) (n : ℕ) (x : V → ℝ) (i : V) (w : Fin n → ℝ × (V → ℝ)) :
    deriv (fun s ↦ iteratedFDerivWithin ℝ n F (Icc l u ×ˢ univ) (r, Function.update x i s) w)
        (x i) =
      iteratedFDerivWithin ℝ (n + 1) F (Icc l u ×ˢ univ) (r, x)
        (Fin.cons ((0 : ℝ), (Pi.single i (1 : ℝ) : V → ℝ)) w) := by
  have hu : UniqueDiffOn ℝ (Icc l u ×ˢ (univ : Set (V → ℝ))) := strip_uniqueDiffOn hlu
  have hpt : (r, x) ∈ Icc l u ×ˢ (univ : Set (V → ℝ)) := ⟨hr, mem_univ _⟩
  have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ n F (Icc l u ×ˢ univ))
      (Icc l u ×ˢ univ) (r, x) := by
    have h1 := (hF.contDiffWithinAt hpt).iteratedFDerivWithin_right (m := 1) (i := n) hu
      (by simp) hpt
    exact h1.differentiableWithinAt one_ne_zero
  have hline : HasDerivWithinAt (fun s : ℝ ↦ ((r, Function.update x i s) : ℝ × (V → ℝ)))
      ((0 : ℝ), (Pi.single i (1 : ℝ) : V → ℝ)) univ (x i) :=
    (strip_line_hasDerivAt r x i).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ ↦ ((r, Function.update x i s) : ℝ × (V → ℝ)))
      univ (Icc l u ×ˢ univ) :=
    fun s _ ↦ ⟨hr, mem_univ _⟩
  have happ : HasFDerivWithinAt (fun y ↦ iteratedFDerivWithin ℝ n F (Icc l u ×ˢ univ) y w)
      ((fderivWithin ℝ (iteratedFDerivWithin ℝ n F (Icc l u ×ˢ univ))
        (Icc l u ×ˢ univ) (r, x)).flipMultilinear w)
      (Icc l u ×ˢ univ) (r, x) :=
    hdiff.hasFDerivWithinAt.continuousMultilinear_apply_const w
  have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
  have happ' : HasFDerivWithinAt (fun y ↦ iteratedFDerivWithin ℝ n F (Icc l u ×ˢ univ) y w)
      ((fderivWithin ℝ (iteratedFDerivWithin ℝ n F (Icc l u ×ˢ univ))
        (Icc l u ×ˢ univ) (r, x)).flipMultilinear w)
      (Icc l u ×ˢ univ) (r, Function.update x i (x i)) := by
    rw [hupd]; exact happ
  have hcomp := happ'.comp_hasDerivWithinAt (x i) hline hmaps
  have hd := (hcomp.hasDerivAt univ_mem).deriv
  rw [iteratedFDerivWithin_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  exact hd.trans (by simp)

theorem spatialPartial_eq_jet {V : Type} [Fintype V] {l u : ℝ} (hlu : l < u)
    (U : ℝ → (V → ℝ) → ℝ) (hF : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc l u ×ˢ univ)) :
    ∀ is : List V, ∀ r ∈ Icc l u, ∀ x : V → ℝ,
      spatialPartial is (U r) x =
        iteratedFDerivWithin ℝ is.length (Function.uncurry U) (Icc l u ×ˢ univ) (r, x) (vec is) := by
  intro is
  induction is with
  | nil =>
    intro r _ x
    simp [spatialPartial, iteratedFDerivWithin_zero_apply]
  | cons i is ih =>
    intro r hr x
    have hinner : (fun s : ℝ ↦ spatialPartial is (U r) (Function.update x i s)) =
        fun s ↦ iteratedFDerivWithin ℝ is.length (Function.uncurry U) (Icc l u ×ˢ univ)
          (r, Function.update x i s) (vec is) :=
      funext fun s ↦ ih r hr _
    have hj := jet_coordinate_deriv hlu hF hr is.length x i (vec is)
    have key : spatialPartial (i :: is) (U r) x =
        deriv (fun s : ℝ ↦ spatialPartial is (U r) (Function.update x i s)) (x i) := rfl
    rw [key, hinner, hj, vec_cons]
    rfl

theorem main : StripSpatialJets := by
  intro V _ l u U hlu
  dsimp only
  intro hF is
  refine ⟨?_, fun r hr x ↦ spatialPartial_eq_jet hlu U hF is r hr x⟩
  have hg : ContDiffOn ℝ ∞
      (fun p : ℝ × (V → ℝ) ↦ iteratedFDerivWithin ℝ is.length (Function.uncurry U)
        (Icc l u ×ˢ univ) p (vec is)) (Icc l u ×ˢ univ) := by
    intro p hp
    have h1 := (hF.contDiffWithinAt hp).iteratedFDerivWithin_right (m := ∞)
      (i := is.length) (strip_uniqueDiffOn hlu) (by simp) hp
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin is.length ↦ ℝ × (V → ℝ)) ℝ (vec is)
      |>.contDiff.comp_contDiffWithinAt h1)
  exact hg.congr fun p hp ↦ spatialPartial_eq_jet hlu U hF is p.1 hp.1 p.2

end

end SpinGlass.W.GC008
