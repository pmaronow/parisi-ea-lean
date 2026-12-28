-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK041

open MeasureTheory ProbabilityTheory SpinGlass SpinGlass.BP.GK

noncomputable section

abbrev KernelHyp (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter) : Prop :=
  ∀ (q r : ℝ) (tail : List ℝ), IsFieldKernel
    (fun bx : Coefficients V ↦ SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
    (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)

section Lists

theorem eq_of_getElem_eq_of_pairwise {l : List ℝ} (hl : l.Pairwise (· < ·)) {i j : Fin l.length}
    (h : l[i] = l[j]) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (ne_of_lt ((List.pairwise_iff_getElem.1 hl) i j i.isLt j.isLt hij))
  · exact hij
  · exact absurd h.symm (ne_of_lt ((List.pairwise_iff_getElem.1 hl) j i j.isLt i.isLt hij))

theorem injective_of_getElem {old new : List ℝ} (hpo : old.Pairwise (· < ·))
    (e : Fin old.length → Fin new.length) (he : ∀ j, new[e j] = old[j]) :
    Function.Injective e := by
  intro a b h
  apply eq_of_getElem_eq_of_pairwise hpo
  rw [← he a, ← he b]
  exact congrArg (fun k : Fin new.length ↦ new[k]) h

theorem headD_append_eq (pre : List ℝ) (l m u : ℝ) (tail : List ℝ) :
    (pre ++ (l :: m :: u :: tail)).headD 0 = (pre ++ (l :: u :: tail)).headD 0 := by
  cases pre <;> simp

end Lists

section Measurability

variable {V : Type} [Fintype V]

theorem measurable_consField {V : Type} [Fintype V] {n : ℕ} (x : V → ℝ) (i : Fin (n + 1)) :
    Measurable (fun fs : Fin n → V → ℝ ↦ (Fin.cons x fs : Fin (n + 1) → V → ℝ) i) := by
  induction i using Fin.cases with
  | zero => simp
  | succ j => simp only [Fin.cons_succ]; exact measurable_pi_apply j

theorem measurable_consFields {n : ℕ} (x : V → ℝ) :
    Measurable (fun fs : Fin n → V → ℝ ↦ (Fin.cons x fs : Fin (n + 1) → V → ℝ)) :=
  measurable_pi_iff.mpr (fun i ↦ measurable_consField x i)

theorem measurable_index {V : Type} [Fintype V] {m n : ℕ} (e : Fin m → Fin n) :
    Measurable (fun ys : Fin n → V → ℝ ↦ ys ∘ e) :=
  measurable_pi_iff.mpr (fun k ↦ measurable_pi_apply (e k))

theorem cons_comp_eq {V : Type} [Fintype V] {n n' : ℕ} (x : V → ℝ) (fs : Fin n → V → ℝ)
    (e : Fin (n' + 1) → Fin (n + 1)) (e' : Fin n' → Fin n) (he0 : e 0 = 0)
    (hsucc : ∀ j, e j.succ = (e' j).succ) :
    (Fin.cons x fs : Fin (n + 1) → V → ℝ) ∘ e = Fin.cons x (fs ∘ e') := by
  funext k
  induction k using Fin.cases with
  | zero => simp [he0]
  | succ j => simp [hsucc]

end Measurability

section Paths

variable {V : Type} [Fintype V]

theorem recordedPathMean_cons_cons (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (p r : ℝ)
    (t : List ℝ) (G : (Fin (p :: r :: t).length → V → ℝ) → Config V → ℝ) (x : V → ℝ) :
    recordedPathMean b c ν (p :: r :: t) G x =
      tiltedGridStep b c ν p r t x
        (fun y ↦ recordedPathMean b c ν (r :: t) (fun fs σ ↦ G (Fin.cons x fs) σ) y) := rfl

theorem recordedPathMean_cons (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (p : ℝ)
    (M : List ℝ) (hM : M ≠ []) (G : (Fin (p :: M).length → V → ℝ) → Config V → ℝ) (x : V → ℝ) :
    recordedPathMean b c ν (p :: M) G x =
      tiltedGridStep b c ν p (M.headD 0) M.tail x
        (fun y ↦ recordedPathMean b c ν M (fun fs σ ↦ G (Fin.cons x fs) σ) y) := by
  obtain ⟨r, t, rfl⟩ := List.exists_cons_of_ne_nil hM
  exact recordedPathMean_cons_cons b c ν p r t G x

theorem finiteGridValue_cons_congr (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (p r : ℝ) (t t' : List ℝ)
    (h : ∀ y, finiteGridValue bonds c ν (r :: t) y = finiteGridValue bonds c ν (r :: t') y)
    (x : V → ℝ) :
    finiteGridValue bonds c ν (p :: r :: t) x = finiteGridValue bonds c ν (p :: r :: t') x := by
  have hfun : finiteGridValue bonds c ν (r :: t) = finiteGridValue bonds c ν (r :: t') :=
    funext h
  simp only [finiteGridValue, hfun]

theorem finiteGridValue_cons_congr' (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (p : ℝ) (M M' : List ℝ) (hM : M ≠ []) (hM' : M' ≠ []) (hh : M.headD 0 = M'.headD 0)
    (h : ∀ y, finiteGridValue bonds c ν M y = finiteGridValue bonds c ν M' y) (x : V → ℝ) :
    finiteGridValue bonds c ν (p :: M) x = finiteGridValue bonds c ν (p :: M') x := by
  obtain ⟨r, t, rfl⟩ := List.exists_cons_of_ne_nil hM
  obtain ⟨r', t', rfl⟩ := List.exists_cons_of_ne_nil hM'
  simp only [List.headD_cons] at hh
  subst hh
  exact finiteGridValue_cons_congr bonds c ν p r t t' h x

theorem tiltedGridStep_congr (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (p : ℝ)
    (M M' : List ℝ) (hM : M ≠ []) (hM' : M' ≠ []) (hh : M.headD 0 = M'.headD 0)
    (h : ∀ y, finiteGridValue bonds c ν M y = finiteGridValue bonds c ν M' y)
    (g : (V → ℝ) → ℝ) (x : V → ℝ) :
    tiltedGridStep bonds c ν p (M.headD 0) M.tail x g =
      tiltedGridStep bonds c ν p (M'.headD 0) M'.tail x g := by
  obtain ⟨r, t, rfl⟩ := List.exists_cons_of_ne_nil hM
  obtain ⟨r', t', rfl⟩ := List.exists_cons_of_ne_nil hM'
  simp only [List.headD_cons] at hh
  subst hh
  have hx := finiteGridValue_cons_congr bonds c ν p r t t' h x
  have hfun : finiteGridValue bonds c ν (r :: t) = finiteGridValue bonds c ν (r :: t') :=
    funext h
  simp only [List.headD_cons, List.tail_cons, tiltedGridStep, hx, hfun]

theorem value_transport (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (l m u : ℝ)
    (tail : List ℝ)
    (hVal : ∀ y, finiteGridValue b c ν (l :: m :: u :: tail) y =
      finiteGridValue b c ν (l :: u :: tail) y) (pre : List ℝ) :
    ∀ y, finiteGridValue b c ν (pre ++ (l :: m :: u :: tail)) y =
      finiteGridValue b c ν (pre ++ (l :: u :: tail)) y := by
  induction pre with
  | nil => exact fun y ↦ hVal y
  | cons p pre ih =>
    intro y
    simp only [List.cons_append]
    exact finiteGridValue_cons_congr' b c ν p _ _ (by simp) (by simp)
      (headD_append_eq pre l m u tail) ih y

end Paths

section Bind

variable {V : Type} [Fintype V]

theorem integral_bind_eq_integral {V : Type} [Fintype V] (μ : Measure (V → ℝ)) [IsProbabilityMeasure μ]
    (κ : (V → ℝ) → Measure (V → ℝ)) (hκ : Measurable κ)
    (hκp : ∀ y, IsProbabilityMeasure (κ y)) (R : (V → ℝ) → ℝ)
    (hint : Integrable R (μ.bind κ)) :
    ∫ y, (∫ z, R z ∂κ y) ∂μ = ∫ z, R z ∂(μ.bind κ) := by
  let η : Kernel (V → ℝ) (V → ℝ) := ⟨κ, hκ⟩
  have : IsMarkovKernel η := ⟨hκp⟩
  let ζ : Kernel Unit (V → ℝ) := Kernel.const Unit μ
  have hint' : Integrable R ((η ∘ₖ ζ) ()) := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    exact hint
  have h := Kernel.integral_comp (η := η) (κ := ζ) (a := ()) hint'
  rw [Kernel.comp_apply, Kernel.const_apply] at h
  exact h.symm

end Bind

section Chain

variable {V : Type} [Fintype V]

theorem kernel_chain {c : ℝ} {ν : OrderParameter} (hK : KernelHyp V c ν)
    (b : Bond V → ℝ) (l m u : ℝ) (tail : List ℝ)
    (hKer : ∀ x, (SpinGlass.BP.GRID0.tiltedStepLaw b c ν l m (u :: tail) x).bind
        (SpinGlass.BP.GRID0.tiltedStepLaw b c ν m u tail) =
          SpinGlass.BP.GRID0.tiltedStepLaw b c ν l u tail x)
    (R : (V → ℝ) → ℝ) (hR : Measurable R) (C : ℝ) (hRC : ∀ z, |R z| ≤ C)
    (hHm : Measurable (fun y ↦ tiltedGridStep b c ν m u tail y R)) (CH : ℝ)
    (hHC : ∀ y, |tiltedGridStep b c ν m u tail y R| ≤ CH) (x : V → ℝ) :
    tiltedGridStep b c ν l m (u :: tail) x (fun y ↦ tiltedGridStep b c ν m u tail y R) =
      tiltedGridStep b c ν l u tail x R := by
  have hmu : ∀ y, tiltedGridStep b c ν m u tail y R =
      ∫ z, R z ∂(SpinGlass.BP.GRID0.tiltedStepLaw b c ν m u tail y) :=
    fun y ↦ (((hK m u tail).2 (b, y)).2 R hR ⟨C, hRC⟩).2
  have hlm : tiltedGridStep b c ν l m (u :: tail) x (fun y ↦ tiltedGridStep b c ν m u tail y R) =
      ∫ y, tiltedGridStep b c ν m u tail y R
        ∂(SpinGlass.BP.GRID0.tiltedStepLaw b c ν l m (u :: tail) x) :=
    (((hK l m (u :: tail)).2 (b, x)).2 _ hHm ⟨CH, hHC⟩).2
  have hlu : tiltedGridStep b c ν l u tail x R =
      ∫ z, R z ∂(SpinGlass.BP.GRID0.tiltedStepLaw b c ν l u tail x) :=
    (((hK l u tail).2 (b, x)).2 R hR ⟨C, hRC⟩).2
  have hprob : IsProbabilityMeasure (SpinGlass.BP.GRID0.tiltedStepLaw b c ν l m (u :: tail) x) :=
    ((hK l m (u :: tail)).2 (b, x)).1
  have hpair : Measurable (fun y : V → ℝ ↦ ((b, y) : SpinGlass.BP.GK.Coefficients V)) :=
    measurable_const.prodMk measurable_id
  have hκ0 := (hK m u tail).1.comp hpair
  have hκ : Measurable (fun y : V → ℝ ↦ SpinGlass.BP.GRID0.tiltedStepLaw b c ν m u tail y) := by
    exact hκ0
  have hκp : ∀ y, IsProbabilityMeasure (SpinGlass.BP.GRID0.tiltedStepLaw b c ν m u tail y) :=
    fun y ↦ ((hK m u tail).2 (b, y)).1
  have hint : Integrable R ((SpinGlass.BP.GRID0.tiltedStepLaw b c ν l m (u :: tail) x).bind
      (SpinGlass.BP.GRID0.tiltedStepLaw b c ν m u tail)) := by
    rw [hKer x]
    exact ((((hK l u tail).2 (b, x)).2 R hR ⟨C, hRC⟩).1)
  have : IsProbabilityMeasure (SpinGlass.BP.GRID0.tiltedStepLaw b c ν l m (u :: tail) x) :=
    hprob
  rw [hlm, hlu, ← hKer x]
  rw [← integral_bind_eq_integral
    (SpinGlass.BP.GRID0.tiltedStepLaw b c ν l m (u :: tail) x)
    (fun y ↦ SpinGlass.BP.GRID0.tiltedStepLaw b c ν m u tail y) hκ hκp R hint]
  congr 1
  funext y
  exact hmu y

end Chain

section Slices

variable {V : Type} [Fintype V]

theorem recordedPath_slice {c : ℝ} {ν : OrderParameter} (hRPB : RecordedPathBounds)
    (hK : KernelHyp V c ν) (b : Bond V → ℝ) (levels : List ℝ)
    (T : (Fin levels.length → V → ℝ) → Config V → ℝ)
    (hT : Measurable (fun p : (Fin levels.length → V → ℝ) × Config V ↦ T p.1 p.2)) (C : ℝ)
    (hC : ∀ p σ, |T p σ| ≤ C) :
    Measurable (fun x : V → ℝ ↦ recordedPathMean b c ν levels T x) ∧
      ∀ x, |recordedPathMean b c ν levels T x| ≤ C := by
  have h := hRPB V c ν hK levels (fun p ↦ T p.2.1 p.2.2) (hT.comp measurable_snd) C
    (fun y ↦ hC y.2.1 y.2.2)
  exact ⟨h.1.comp (measurable_const.prodMk measurable_id), fun x ↦ h.2 (b, x)⟩

end Slices

section Claim

variable {V : Type} [Fintype V]

theorem base_case {c : ℝ} {ν : OrderParameter} (hRPB : RecordedPathBounds)
    (hK : KernelHyp V c ν) (b : Bond V → ℝ) (l m u : ℝ) (tail : List ℝ)
    (hKer : ∀ x, (SpinGlass.BP.GRID0.tiltedStepLaw b c ν l m (u :: tail) x).bind
        (SpinGlass.BP.GRID0.tiltedStepLaw b c ν m u tail) =
          SpinGlass.BP.GRID0.tiltedStepLaw b c ν l u tail x)
    (e : Fin (l :: u :: tail).length → Fin (l :: m :: u :: tail).length)
    (he : ∀ j, (l :: m :: u :: tail)[e j] = (l :: u :: tail)[j])
    (hpn : (l :: m :: u :: tail).Pairwise (· < ·))
    (F : (Fin (l :: u :: tail).length → V → ℝ) → Config V → ℝ)
    (hF : Measurable (fun p : (Fin (l :: u :: tail).length → V → ℝ) × Config V ↦ F p.1 p.2))
    (C : ℝ) (hC : ∀ p σ, |F p σ| ≤ C) (x : V → ℝ) :
    recordedPathMean b c ν (l :: m :: u :: tail) (fun ys σ ↦ F (ys ∘ e) σ) x =
      recordedPathMean b c ν (l :: u :: tail) F x := by
  have he0 : e 0 = 0 := eq_of_getElem_eq_of_pairwise hpn (by rw [he 0]; rfl)
  have hsucc : ∀ j : Fin (u :: tail).length, e j.succ = j.succ.succ := by
    intro j
    apply eq_of_getElem_eq_of_pairwise hpn
    rw [he j.succ]
    simp
  have hid : ∀ (y : V → ℝ) (fs : Fin (u :: tail).length → V → ℝ),
      (Fin.cons x (Fin.cons y fs : Fin (m :: u :: tail).length → V → ℝ) :
        Fin (l :: m :: u :: tail).length → V → ℝ) ∘ e = Fin.cons x fs := by
    intro y fs
    rw [cons_comp_eq x (Fin.cons y fs) e (fun j ↦ j.succ) he0 hsucc]
    congr 1
  have hFx : Measurable (fun p : (Fin (u :: tail).length → V → ℝ) × Config V ↦
      F (Fin.cons x p.1) p.2) :=
    hF.comp (((measurable_consFields (n := (u :: tail).length) x).comp measurable_fst).prodMk
      measurable_snd)
  have hRm := recordedPath_slice hRPB hK b (u :: tail) (fun fs σ ↦ F (Fin.cons x fs) σ) hFx C
    (fun p σ ↦ hC _ _)
  have hGm : Measurable (fun p : (Fin (m :: u :: tail).length → V → ℝ) × Config V ↦
      F ((Fin.cons x p.1 : Fin (l :: m :: u :: tail).length → V → ℝ) ∘ e) p.2) := by
    have h1 : Measurable (fun fs : Fin (m :: u :: tail).length → V → ℝ ↦
        (Fin.cons x fs : Fin (l :: m :: u :: tail).length → V → ℝ) ∘ e) :=
      (measurable_index e).comp (measurable_consFields (n := (m :: u :: tail).length) x)
    exact hF.comp ((h1.comp measurable_fst).prodMk measurable_snd)
  have hH := recordedPath_slice hRPB hK b (m :: u :: tail)
    (fun fs σ ↦ F ((Fin.cons x fs : Fin (l :: m :: u :: tail).length → V → ℝ) ∘ e) σ) hGm C
    (fun p σ ↦ hC _ _)
  have hG : ∀ y : V → ℝ, recordedPathMean b c ν (m :: u :: tail)
      (fun fs σ ↦ F ((Fin.cons x fs : Fin (l :: m :: u :: tail).length → V → ℝ) ∘ e) σ) y =
      tiltedGridStep b c ν m u tail y
        (fun z ↦ recordedPathMean b c ν (u :: tail) (fun fs σ ↦ F (Fin.cons x fs) σ) z) := by
    intro y
    rw [recordedPathMean_cons_cons]
    congr 1
    funext z
    congr 1
    funext fs σ
    show F ((Fin.cons x (Fin.cons y fs : Fin (m :: u :: tail).length → V → ℝ) :
      Fin (l :: m :: u :: tail).length → V → ℝ) ∘ e) σ = F (Fin.cons x fs) σ
    rw [hid y fs]
  have hHm : Measurable (fun y ↦ tiltedGridStep b c ν m u tail y
      (fun z ↦ recordedPathMean b c ν (u :: tail) (fun fs σ ↦ F (Fin.cons x fs) σ) z)) := by
    have heq : (fun y ↦ tiltedGridStep b c ν m u tail y
        (fun z ↦ recordedPathMean b c ν (u :: tail) (fun fs σ ↦ F (Fin.cons x fs) σ) z)) =
        (fun y ↦ recordedPathMean b c ν (m :: u :: tail)
          (fun fs σ ↦ F ((Fin.cons x fs : Fin (l :: m :: u :: tail).length → V → ℝ) ∘ e) σ) y) :=
      funext fun y ↦ (hG y).symm
    rw [heq]
    exact hH.1
  have hHb : ∀ y, |tiltedGridStep b c ν m u tail y
      (fun z ↦ recordedPathMean b c ν (u :: tail) (fun fs σ ↦ F (Fin.cons x fs) σ) z)| ≤ C := by
    intro y
    rw [← hG y]
    exact hH.2 y
  calc recordedPathMean b c ν (l :: m :: u :: tail) (fun ys σ ↦ F (ys ∘ e) σ) x
      = tiltedGridStep b c ν l m (u :: tail) x (fun y ↦ tiltedGridStep b c ν m u tail y
        (fun z ↦ recordedPathMean b c ν (u :: tail) (fun fs σ ↦ F (Fin.cons x fs) σ) z)) := by
        rw [recordedPathMean_cons_cons]
        congr 1
        funext y
        exact hG y
    _ = tiltedGridStep b c ν l u tail x (fun z ↦ recordedPathMean b c ν (u :: tail)
        (fun fs σ ↦ F (Fin.cons x fs) σ) z) :=
        kernel_chain hK b l m u tail hKer _ hRm.1 C hRm.2 hHm C hHb x
    _ = recordedPathMean b c ν (l :: u :: tail) F x :=
        (recordedPathMean_cons_cons b c ν l u tail F x).symm

theorem main_claim {c : ℝ} {ν : OrderParameter} (hRPB : RecordedPathBounds)
    (hK : KernelHyp V c ν) (b : Bond V → ℝ) (l m u : ℝ) (tail : List ℝ)
    (hVal : ∀ y, finiteGridValue b c ν (l :: m :: u :: tail) y =
      finiteGridValue b c ν (l :: u :: tail) y)
    (hKer : ∀ x, (SpinGlass.BP.GRID0.tiltedStepLaw b c ν l m (u :: tail) x).bind
        (SpinGlass.BP.GRID0.tiltedStepLaw b c ν m u tail) =
          SpinGlass.BP.GRID0.tiltedStepLaw b c ν l u tail x)
    (pre : List ℝ) :
    ∀ (old new : List ℝ), old = pre ++ (l :: u :: tail) → new = pre ++ (l :: m :: u :: tail) →
      old.Pairwise (· < ·) → new.Pairwise (· < ·) →
      ∀ e : Fin old.length → Fin new.length, (∀ j, new[e j] = old[j]) →
      ∀ F : (Fin old.length → V → ℝ) → Config V → ℝ,
      Measurable (fun p : (Fin old.length → V → ℝ) × Config V ↦ F p.1 p.2) →
      ∀ C : ℝ, (∀ p σ, |F p σ| ≤ C) → ∀ x : V → ℝ,
      recordedPathMean b c ν new (fun ys σ ↦ F (ys ∘ e) σ) x =
        recordedPathMean b c ν old F x := by
  induction pre with
  | nil =>
    intro old new hold hnew hpo hpn e he F hF C hC x
    subst hold hnew
    exact base_case hRPB hK b l m u tail hKer e he hpn F hF C hC x
  | cons p pre ih =>
    intro old new hold hnew hpo hpn e he F hF C hC x
    have hold' : old = p :: (pre ++ (l :: u :: tail)) := by rw [hold]; rfl
    have hnew' : new = p :: (pre ++ (l :: m :: u :: tail)) := by rw [hnew]; rfl
    subst hold' hnew'
    have hpo' : (pre ++ (l :: u :: tail)).Pairwise (· < ·) := hpo.of_cons
    have hpn' : (pre ++ (l :: m :: u :: tail)).Pairwise (· < ·) := hpn.of_cons
    have hMne : (pre ++ (l :: m :: u :: tail)) ≠ [] := by simp
    have hM'ne : (pre ++ (l :: u :: tail)) ≠ [] := by simp
    have he0 : e 0 = 0 := eq_of_getElem_eq_of_pairwise hpn (by rw [he 0]; rfl)
    have hsucc_ne : ∀ j : Fin (pre ++ (l :: u :: tail)).length, (e j.succ : ℕ) ≠ 0 := by
      intro j h
      have h2 : e j.succ = e 0 := by
        rw [he0]
        exact Fin.ext h
      exact Fin.succ_ne_zero j (injective_of_getElem hpo e he h2)
    obtain ⟨e', he'⟩ : ∃ e' : Fin (pre ++ (l :: u :: tail)).length →
        Fin (pre ++ (l :: m :: u :: tail)).length, ∀ j, e j.succ = (e' j).succ :=
      ⟨fun j ↦ ⟨(e j.succ).val - 1, by
          have h1 := (e j.succ).isLt
          have h2 := hsucc_ne j
          simp only [List.length_cons] at h1 ⊢
          omega⟩,
        fun j ↦ Fin.ext (by
          have h2 := hsucc_ne j
          simp only [Fin.val_succ]
          omega)⟩
    have he'' : ∀ j, (pre ++ (l :: m :: u :: tail))[e' j] = (pre ++ (l :: u :: tail))[j] := by
      intro j
      have h1 := he j.succ
      simp only [he' j] at h1
      simpa using h1
    have hF' : Measurable (fun q : (Fin (pre ++ (l :: u :: tail)).length → V → ℝ) × Config V ↦
        F (Fin.cons x q.1) q.2) :=
      hF.comp (((measurable_consFields (n := (pre ++ (l :: u :: tail)).length) x).comp
        measurable_fst).prodMk measurable_snd)
    have hC' : ∀ (q : Fin (pre ++ (l :: u :: tail)).length → V → ℝ) σ,
        |F (Fin.cons x q) σ| ≤ C := fun q σ ↦ hC _ _
    rw [recordedPathMean_cons b c ν p _ hMne, recordedPathMean_cons b c ν p _ hM'ne]
    rw [tiltedGridStep_congr b c ν p _ _ hMne hM'ne (headD_append_eq pre l m u tail)
      (value_transport b c ν l m u tail hVal pre)]
    congr 1
    funext y
    refine (congrArg (fun G ↦ recordedPathMean b c ν (pre ++ (l :: m :: u :: tail)) G y)
      ?_).trans (ih (pre ++ (l :: u :: tail)) (pre ++ (l :: m :: u :: tail)) rfl rfl hpo' hpn' e'
        he'' (fun fs σ ↦ F (Fin.cons x fs) σ) hF' C hC' y)
    funext fs σ
    exact congrArg (fun g ↦ F g σ) (cons_comp_eq x fs e e' he0 he')

end Claim

theorem main : SpinGlass.BP.GK.RecordedPathInsertion := by
  intro hRPB V _ c ν hEq hK pre tail l m u hcum old new hpn e he f hf hC' b x
  obtain ⟨C, hC⟩ := hC'
  have hsub : List.Sublist (l :: m :: u :: tail) new :=
    (List.suffix_append pre (l :: m :: u :: tail)).sublist
  have hL : (l :: m :: u :: tail).Pairwise (· < ·) := hpn.sublist hsub
  have hlm : l < m := (List.pairwise_cons.1 hL).1 m (by simp)
  have hmu : m < u := (List.pairwise_cons.1 (List.pairwise_cons.1 hL).2).1 u (by simp)
  have hosub : List.Sublist (l :: u :: tail) (l :: m :: u :: tail) :=
    List.Sublist.cons_cons l (List.Sublist.cons m (List.Sublist.refl _))
  have hpo : old.Pairwise (· < ·) := hpn.sublist (List.Sublist.append_left hosub pre)
  have hEqb := hEq b l m u tail hlm.le hmu.le hcum
  exact main_claim hRPB hK b l m u tail (fun y ↦ congrFun hEqb.1 y) (fun x' ↦ hEqb.2 x') pre
    old new rfl rfl hpo hpn e he (fun ys σ ↦ f (ys, σ)) hf C (fun p σ ↦ hC (p, σ)) x

end

end SpinGlass.W.GK041
