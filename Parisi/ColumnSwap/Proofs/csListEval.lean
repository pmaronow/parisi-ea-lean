module
public import Parisi.ColumnSwap.Statements.Exchange

namespace Parisi.ColumnSwap.Proofs

open Parisi.ColumnSwap

variable {d : Dim} {L : Side}

private lemma csLE_first_mul {n : ℕ} {f g : Parisi.Spatial.Test d L}
    (hf : Parisi.Spatial.First n f) (hg : Parisi.Spatial.First n g) :
    Parisi.Spatial.First n (fun σ => f σ * g σ) := by
  intro σ τ h
  show f σ * g σ = f τ * g τ
  rw [hf σ τ h, hg σ τ h]

private lemma csLE_first_add {n : ℕ} {f g : Parisi.Spatial.Test d L} (c : ℝ)
    (hf : Parisi.Spatial.First n f) (hg : Parisi.Spatial.First n g) :
    Parisi.Spatial.First n (fun σ => c * f σ + g σ) := by
  intro σ τ h
  show c * f σ + g σ = c * f τ + g τ
  rw [hf σ τ h, hg σ τ h]

private lemma csLE_first_list {n : ℕ} {Y : Type} (l : List (ℝ × Y))
    (g : Y → Parisi.Spatial.Test d L)
    (hg : ∀ a ∈ l, Parisi.Spatial.First n (g a.2)) :
    Parisi.Spatial.First n (fun σ => (l.map fun a => a.1 * g a.2 σ).sum) := by
  induction l with
  | nil =>
    intro σ τ _
    simp
  | cons a t ih =>
    have hA : Parisi.Spatial.First n (g a.2) := hg a (by simp)
    have hT : ∀ b ∈ t, Parisi.Spatial.First n (g b.2) := fun b hb => hg b (by simp [hb])
    have hS : Parisi.Spatial.First n (fun σ => (t.map fun b => b.1 * g b.2 σ).sum) := ih hT
    intro σ τ h
    have e1 : g a.2 σ = g a.2 τ := hA σ τ h
    have e2 : (t.map fun b => b.1 * g b.2 σ).sum = (t.map fun b => b.1 * g b.2 τ).sum :=
      hS σ τ h
    simp only [List.map_cons, List.sum_cons, e1, e2]

private lemma csLE_expect_zero {n : ℕ} {p : Parameters} {i : Parisi.Spatial.System}
    {B : Finset (Torus d L)} (hl : laws p i d L n) :
    Parisi.Spatial.expect p i B (fun _ => (0 : ℝ)) = 0 := by
  rw [(hl B).2.2 (fun _ => (0 : ℝ)) (fun _ _ _ => rfl)]
  simp

private lemma csLE_expect_lin {n : ℕ} {p : Parameters} {i : Parisi.Spatial.System}
    {B : Finset (Torus d L)} (hl : laws p i d L n) (c : ℝ)
    {f g : Parisi.Spatial.Test d L}
    (hf : Parisi.Spatial.First n f) (hg : Parisi.Spatial.First n g) :
    Parisi.Spatial.expect p i B (fun σ => c * f σ + g σ) =
      c * Parisi.Spatial.expect p i B f + Parisi.Spatial.expect p i B g := by
  rw [(hl B).2.2 _ (csLE_first_add c hf hg), (hl B).2.2 f hf, (hl B).2.2 g hg,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma csLE_expect_list {n : ℕ} {p : Parameters} {i : Parisi.Spatial.System}
    {B : Finset (Torus d L)} (hl : laws p i d L n) {Y : Type}
    (g : Y → Parisi.Spatial.Test d L) (h : Parisi.Spatial.Test d L)
    (hh : Parisi.Spatial.First n h) (l : List (ℝ × Y))
    (hg : ∀ a ∈ l, Parisi.Spatial.First n (g a.2)) :
    Parisi.Spatial.expect p i B (fun σ => h σ * (l.map fun a => a.1 * g a.2 σ).sum) =
      (l.map fun a => a.1 * Parisi.Spatial.expect p i B (fun σ => h σ * g a.2 σ)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, mul_zero]
    exact csLE_expect_zero hl
  | cons a t ih =>
    have hA : Parisi.Spatial.First n (g a.2) := hg a (by simp)
    have hT : ∀ b ∈ t, Parisi.Spatial.First n (g b.2) := fun b hb => hg b (by simp [hb])
    have hS := ih hT
    calc Parisi.Spatial.expect p i B
          (fun σ => h σ * ((a :: t).map fun b => b.1 * g b.2 σ).sum)
        = Parisi.Spatial.expect p i B
            (fun σ => a.1 * (h σ * g a.2 σ) + h σ * (t.map fun b => b.1 * g b.2 σ).sum) := by
          congr 1
          funext σ
          simp only [List.map_cons, List.sum_cons]
          ring
      _ = a.1 * Parisi.Spatial.expect p i B (fun σ => h σ * g a.2 σ) +
            Parisi.Spatial.expect p i B (fun σ => h σ * (t.map fun b => b.1 * g b.2 σ).sum) :=
          csLE_expect_lin hl a.1 (csLE_first_mul hh hA) (csLE_first_mul hh (csLE_first_list t g hT))
      _ = (((a :: t).map fun b => b.1 *
            Parisi.Spatial.expect p i B (fun σ => h σ * g b.2 σ))).sum := by
          rw [hS]
          simp only [List.map_cons, List.sum_cons]

private lemma csLE_mean_lin {V : Type} [Fintype V] (c : ℝ) (f g : V → ℝ) :
    Parisi.mean (fun x => c * f x + g x) = c * Parisi.mean f + Parisi.mean g := by
  unfold Parisi.mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma csLE_mean_list {V Y : Type} [Fintype V] (l : List (ℝ × Y))
    (g : Y → V → ℝ) :
    Parisi.mean (fun x => (l.map fun a => a.1 * g a.2 x).sum) =
      (l.map fun a => a.1 * Parisi.mean (g a.2)).sum := by
  induction l with
  | nil => simp [Parisi.mean]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [csLE_mean_lin, ih]

public theorem csListEval : Parisi.csListEvalStatement := by
  unfold Parisi.csListEvalStatement
  intro hFirstNode _hComb p i d L n hl B F l r v R hF hOK
  have hRes : ∀ a ∈ l, Parisi.Spatial.FieldFirst n (Parisi.ColumnSwap.result a.2) :=
    fun a ha => hFirstNode a.2 r n v R (hOK a ha)
  have step : ∀ x, Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B)
      (fun σ => Parisi.ColumnSwap.prodField F (Parisi.ColumnSwap.combine l) σ x) =
      (l.map fun a => a.1 *
        Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B)
          (fun σ => F σ x * Parisi.ColumnSwap.result a.2 σ x)).sum :=
    fun x => csLE_expect_list hl (fun N σ => Parisi.ColumnSwap.result N σ x)
      (fun σ => F σ x) (hF x) l (fun a ha => hRes a ha x)
  have hA : Parisi.ColumnSwap.avg p i B (Parisi.ColumnSwap.prodField F (Parisi.ColumnSwap.combine l)) =
      Parisi.mean (fun x => (l.map fun a => a.1 *
        Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B)
          (fun σ => F σ x * Parisi.ColumnSwap.result a.2 σ x)).sum) := by
    unfold Parisi.ColumnSwap.avg
    exact congrArg Parisi.mean (funext step)
  calc Parisi.ColumnSwap.avg p i B (Parisi.ColumnSwap.prodField F (Parisi.ColumnSwap.combine l))
      = Parisi.mean (fun x => (l.map fun a => a.1 *
          Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B)
            (fun σ => F σ x * Parisi.ColumnSwap.result a.2 σ x)).sum) := hA
    _ = (l.map fun a => a.1 * Parisi.mean (fun x =>
          Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B)
            (fun σ => F σ x * Parisi.ColumnSwap.result a.2 σ x))).sum :=
        csLE_mean_list l (fun N x => Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B)
          (fun σ => F σ x * Parisi.ColumnSwap.result N σ x))
    _ = Parisi.Spatial.evalList l (Parisi.ColumnSwap.atNode p i B F) := by
        unfold Parisi.Spatial.evalList Parisi.ColumnSwap.atNode Parisi.ColumnSwap.avg
        rfl

end Parisi.ColumnSwap.Proofs
