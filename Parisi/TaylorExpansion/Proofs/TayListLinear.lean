module
public import Parisi.TaylorExpansion.Statements.Evaluation

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem pf_first_mul {n : ℕ} {f g : Config d L → ℝ}
    (hf : First n f) (hg : First n g) : First n (fun σ => f σ * g σ) := by
  intro σ τ h
  simp only [hf σ τ h, hg σ τ h]

private theorem pf_first_evalList {n : ℕ} {X : Type} (l : List (ℝ × X))
    (U : X → Config d L → ℝ) (hU : ∀ a ∈ l, First n (U a.2)) :
    First n (fun σ => evalList l (fun a => U a σ)) := by
  induction l with
  | nil =>
    intro σ τ _
    rfl
  | cons a l ih =>
    have h1 := hU a (by simp)
    have h2 := ih (fun b hb => hU b (by simp [hb]))
    intro σ τ h
    have e1 := h1 σ τ h
    have e2 := h2 σ τ h
    simp only [evalList, List.map_cons, List.sum_cons] at e2 ⊢
    rw [e1, e2]

private theorem pf_linear_evalList (E : Test d L →ₗ[ℝ] ℝ) {X : Type}
    (l : List (ℝ × X)) (U : X → Config d L → ℝ) :
    E (fun σ => evalList l (fun a => U a σ)) = evalList l (fun a => E (U a)) := by
  induction l with
  | nil =>
    have h0 : (fun σ => evalList ([] : List (ℝ × X)) (fun a => U a σ)) = 0 := by
      funext σ
      rfl
    have h1 : evalList ([] : List (ℝ × X)) (fun a => E (U a)) = 0 := rfl
    rw [h0, map_zero, h1]
  | cons a l ih =>
    have hsplit : (fun σ => evalList (a :: l) (fun b => U b σ)) =
        a.1 • U a.2 + (fun σ => evalList l (fun b => U b σ)) := by
      funext σ
      simp only [evalList, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hsplit, map_add, LinearMap.map_smul, ih]
    simp only [evalList, List.map_cons, List.sum_cons, smul_eq_mul]

private theorem pf_evalList_congr {X : Type} (l : List (ℝ × X)) (f g : X → ℝ)
    (h : ∀ a ∈ l, f a.2 = g a.2) :
    evalList l f = evalList l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [evalList, List.map_cons, List.sum_cons] at h2 ⊢
    rw [h1, h2]

private theorem pf_evalList_mul_left {X : Type} (r : ℝ) (f : X → ℝ)
    (l : List (ℝ × X)) :
    r * evalList l f = evalList l (fun a => r * f a) := by
  induction l with
  | nil => simp [evalList]
  | cons a l ih =>
    simp only [evalList, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih]
    ring

private theorem pf_expect_evalList (p : Parisi.Parameters) (i : Parisi.Spatial.System)
    (B : Finset (Parisi.Torus d L)) (n : ℕ) (hL : Parisi.tayLinear p d L)
    {X : Type} (l : List (ℝ × X)) (U : X → Config d L → ℝ)
    (hU : ∀ a ∈ l, First n (U a.2)) :
    expect p i B (fun σ => evalList l (fun a => U a σ)) =
      evalList l (fun a => expect p i B (U a)) := by
  obtain ⟨E, hE, -⟩ := hL i B n
  rw [← hE _ (pf_first_evalList l U hU), pf_linear_evalList E l U]
  apply pf_evalList_congr
  intro a ha
  exact hE _ (hU a ha)

private theorem pf_mean_add {V : Type} [Fintype V] (f g : V → ℝ) :
    Parisi.mean (fun x => f x + g x) = Parisi.mean f + Parisi.mean g := by
  unfold Parisi.mean
  rw [Finset.sum_add_distrib, add_div]

private theorem pf_mean_smul {V : Type} [Fintype V] (c : ℝ) (f : V → ℝ) :
    Parisi.mean (fun x => c * f x) = c * Parisi.mean f := by
  unfold Parisi.mean
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem pf_mean_evalList {V X : Type} [Fintype V] (l : List (ℝ × X))
    (h : X → V → ℝ) :
    Parisi.mean (fun x => evalList l (fun a => h a x)) =
      evalList l (fun a => Parisi.mean (h a)) := by
  induction l with
  | nil => simp [Parisi.mean, evalList]
  | cons a l ih =>
    have hsplit : (fun x => evalList (a :: l) (fun b => h b x)) =
        fun x => a.1 * h a.2 x + evalList l (fun b => h b x) := by
      funext x
      simp only [evalList, List.map_cons, List.sum_cons]
    rw [hsplit, pf_mean_add, pf_mean_smul, ih]
    simp only [evalList, List.map_cons, List.sum_cons]

public theorem TayListLinear : Parisi.TayListLinearStatement := by
  intro p d L hL X l g q F i B hF hl
  have hU : ∀ x, ∀ a ∈ l, First q (fun σ => F σ x * g a.2 σ x) :=
    fun x a ha => pf_first_mul (hF x) (hl a ha x)
  have pt : ∀ x, expect p i B (fun σ => F σ x * evalList l (fun a => g a σ x)) =
      evalList l (fun a => expect p i B (fun σ => F σ x * g a σ x)) := by
    intro x
    have h := pf_expect_evalList p i B q hL l (fun a σ => F σ x * g a σ x) (hU x)
    have hfun : (fun σ => F σ x * evalList l (fun a => g a σ x)) =
        (fun σ => evalList l (fun a => F σ x * g a σ x)) := by
      funext σ
      exact pf_evalList_mul_left (F σ x) (fun a => g a σ x) l
    rw [hfun]
    exact h
  refine ⟨pt, ?_⟩
  have hfun : (fun x => expect p i B (fun σ => F σ x * evalList l (fun a => g a σ x))) =
      (fun x => evalList l (fun a => expect p i B (fun σ => F σ x * g a σ x))) :=
    funext pt
  rw [hfun]
  exact pf_mean_evalList l (fun a x => expect p i B (fun σ => F σ x * g a σ x))

end Parisi.TaylorExpansion.Proofs
