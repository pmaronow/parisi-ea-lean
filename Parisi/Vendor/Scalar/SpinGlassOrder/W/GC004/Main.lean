-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC004

open SpinGlass SpinGlass.BP.GRID0
open scoped BigOperators Classical

noncomputable section

variable {V : Type} [Fintype V]

theorem grid_le_of_mem_getLast? : ∀ (l : List ℝ), l.Pairwise (· < ·) →
    ∀ {r z : ℝ}, r ∈ l → l.getLast? = some z → r ≤ z
  | [], _, _, _, hr, _ => by simp at hr
  | [a], _, r, z, hr, hz => by
      simp only [List.mem_singleton] at hr
      simp only [List.getLast?_singleton, Option.some.injEq] at hz
      exact le_of_eq (hr.trans hz)
  | a :: b :: t, hp, r, z, hr, hz => by
      rw [List.pairwise_cons] at hp
      rw [List.getLast?_cons_cons] at hz
      rcases List.mem_cons.mp hr with rfl | hr'
      · have hbz : b ≤ z :=
          grid_le_of_mem_getLast? (b :: t) hp.2 List.mem_cons_self hz
        exact (hp.1 b List.mem_cons_self).le.trans hbz
      · exact grid_le_of_mem_getLast? (b :: t) hp.2 hr' hz

theorem tailAt_one_eq_nil {p : Trial V} (hp : p.Valid) : p.tailAt 1 = [] := by
  rcases hp.2.2 with ⟨-, hlast, hpair, -⟩
  unfold Trial.tailAt
  rw [List.filter_eq_nil_iff]
  intro r hr
  have hle := grid_le_of_mem_getLast? p.levels hpair hr hlast
  simpa using not_lt.mpr hle

theorem potential_one_eq {p : Trial V} (hp : p.Valid) (b : Bond V → ℝ) (y : V → ℝ) :
    p.potential b 1 y = Real.log (finitePartition (Sum.elim b y)) := by
  unfold Trial.potential
  rw [tailAt_one_eq_nil hp]
  rfl

theorem continuation_one_eq {p : Trial V} (hp : p.Valid) (b : Bond V → ℝ) (y : V → ℝ)
    (f : Config V → ℝ) :
    p.continuation b 1 y f = finiteGibbsMean (Sum.elim b y) f := by
  unfold Trial.continuation
  rw [tailAt_one_eq_nil hp]
  rfl

theorem hasDerivAt_finiteExponent_field (b : Bond V → ℝ) (y : V → ℝ) (i : V) (σ : Config V)
    (a : ℝ) :
    HasDerivAt (fun s ↦ finiteExponent (Sum.elim b (Function.update y i s)) σ) (spin σ i) a := by
  have hterm : ∀ x : V, HasDerivAt (fun s ↦ Function.update y i s x * spin σ x)
      (if x = i then spin σ i else 0) a := by
    intro x
    by_cases hx : x = i
    · subst hx
      simp only [Function.update_self, ite_true]
      simpa only [one_mul] using (hasDerivAt_id' a).mul_const (spin σ x)
    · simp only [hx, ite_false, Function.update_of_ne hx]
      exact hasDerivAt_const a (y x * spin σ x)
  have hE : (fun s ↦ finiteExponent (Sum.elim b (Function.update y i s)) σ) =
      fun s ↦ (∑ e : Bond V, b e * spin σ e.val.out.1 * spin σ e.val.out.2) +
        ∑ x : V, Function.update y i s x * spin σ x := by
    funext s
    simp only [finiteExponent, fieldValue, Sum.elim_inl, Sum.elim_inr]
  rw [hE]
  have h := (HasDerivAt.fun_sum (u := (Finset.univ : Finset V)) (fun x _ ↦ hterm x)).const_add
    (∑ e : Bond V, b e * spin σ e.val.out.1 * spin σ e.val.out.2)
  convert h using 1
  simp

theorem hasDerivAt_finitePartition_field (b : Bond V → ℝ) (y : V → ℝ) (i : V) (a : ℝ) :
    HasDerivAt (fun s ↦ finitePartition (Sum.elim b (Function.update y i s)))
      (∑ σ : Config V, Real.exp (finiteExponent (Sum.elim b (Function.update y i a)) σ) * spin σ i)
      a := by
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Config V))) (fun σ _ ↦
    (hasDerivAt_finiteExponent_field b y i σ a).exp)
  unfold finitePartition
  convert h using 1

theorem hasDerivAt_finiteWeightedSum_field (b : Bond V → ℝ) (y : V → ℝ) (i : V)
    (f : Config V → ℝ) (a : ℝ) :
    HasDerivAt (fun s ↦ ∑ σ : Config V,
        Real.exp (finiteExponent (Sum.elim b (Function.update y i s)) σ) * f σ)
      (∑ σ : Config V,
        Real.exp (finiteExponent (Sum.elim b (Function.update y i a)) σ) * (spin σ i * f σ)) a := by
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Config V))) (fun σ _ ↦
    ((hasDerivAt_finiteExponent_field b y i σ a).exp).mul_const (f σ))
  convert h using 1
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

theorem quotient_identity_real (N N' Z Z' : ℝ) (hZ : Z ≠ 0) :
    (N' * Z - N * Z') / Z ^ 2 = N' / Z - N / Z * (Z' / Z) := by
  field_simp

theorem hasDerivAt_finiteGibbsMean_field (b : Bond V → ℝ) (y : V → ℝ) (i : V)
    (f : Config V → ℝ) (a : ℝ) :
    HasDerivAt (fun s ↦ finiteGibbsMean (Sum.elim b (Function.update y i s)) f)
      (finiteGibbsMean (Sum.elim b (Function.update y i a)) (fun σ ↦ spin σ i * f σ) -
        finiteGibbsMean (Sum.elim b (Function.update y i a)) f *
          finiteGibbsMean (Sum.elim b (Function.update y i a)) (fun σ ↦ spin σ i)) a := by
  have hN := hasDerivAt_finiteWeightedSum_field b y i f a
  have hZ := hasDerivAt_finitePartition_field b y i a
  have hne := (finitePartition_pos (Sum.elim b (Function.update y i a))).ne'
  have h := hN.div hZ hne
  unfold finiteGibbsMean
  convert h using 1
  exact (quotient_identity_real _ _ _ _ hne).symm

theorem hasDerivAt_log_finitePartition_field (b : Bond V → ℝ) (y : V → ℝ) (i : V) (a : ℝ) :
    HasDerivAt (fun s ↦ Real.log (finitePartition (Sum.elim b (Function.update y i s))))
      (finiteGibbsMean (Sum.elim b (Function.update y i a)) (fun σ ↦ spin σ i)) a := by
  have hZ := hasDerivAt_finitePartition_field b y i a
  have h := hZ.log (finitePartition_pos (Sum.elim b (Function.update y i a))).ne'
  unfold finiteGibbsMean
  convert h using 1

theorem coordinatePartial_potential_one {p : Trial V} (hp : p.Valid) (b : Bond V → ℝ)
    (y : V → ℝ) (i : V) :
    coordinatePartial (p.potential b 1) y i = finiteGibbsMean (Sum.elim b y) (fun σ ↦ spin σ i) := by
  have hfun : (fun s ↦ p.potential b 1 (Function.update y i s)) =
      fun s ↦ Real.log (finitePartition (Sum.elim b (Function.update y i s))) := by
    funext s
    exact potential_one_eq hp b _
  unfold coordinatePartial
  rw [hfun, (hasDerivAt_log_finitePartition_field b y i (y i)).deriv, Function.update_eq_self]

theorem magnetization_one_eq {p : Trial V} (hp : p.Valid) (b : Bond V → ℝ) (x : V → ℝ) (i : V) :
    p.magnetization b 1 x i = p.continuation b 1 x (fun σ ↦ spin σ i) := by
  unfold Trial.magnetization
  rw [coordinatePartial_potential_one hp, continuation_one_eq hp]

theorem hessian_one_eq_covariance {p : Trial V} (hp : p.Valid) (b : Bond V → ℝ) (x : V → ℝ) :
    p.hessian b 1 x = p.covariance b 1 x := by
  ext i j
  have hfun : (fun y ↦ coordinatePartial (p.potential b 1) y i) =
      fun y ↦ finiteGibbsMean (Sum.elim b y) (fun σ ↦ spin σ i) := by
    funext y
    exact coordinatePartial_potential_one hp b y i
  simp only [Trial.hessian, fieldHessian]
  rw [hfun]
  unfold coordinatePartial
  rw [(hasDerivAt_finiteGibbsMean_field b x j (fun σ ↦ spin σ i) (x j)).deriv,
    Function.update_eq_self]
  have hc : (fun σ : Config V ↦ spin σ j * spin σ i) = fun σ ↦ spin σ i * spin σ j :=
    funext fun σ ↦ mul_comm _ _
  simp only [Trial.covariance, continuation_one_eq hp]
  rw [hc]

theorem main : SpinGlass.BP.GC.TerminalDerivatives := by
  unfold SpinGlass.BP.GC.TerminalDerivatives
  intro V _ p hp b x
  exact ⟨fun i ↦ magnetization_one_eq hp b x i, hessian_one_eq_covariance hp b x⟩

end

end SpinGlass.W.GC004
