module
public import Parisi.CorrelationAlgebra.Statements.Finite

namespace Parisi.CorrelationAlgebra.Proofs

open Parisi

private theorem draw_prod {V : Type} [Fintype V] [DecidableEq V] (w : Spin V → ℝ)
    (f : Fin 4 → Spin V → ℝ) :
    ∑ σ : Fin 4 → Spin V, (∏ i, w (σ i)) * ∏ i, f i (σ i) = ∏ i, ∑ s, w s * f i s := by
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i s => w s * f i s)).symm

private theorem draw_four {V : Type} [Fintype V] [DecidableEq V] (w : Spin V → ℝ)
    (f₀ f₁ f₂ f₃ : Spin V → ℝ) :
    ∑ σ : Fin 4 → Spin V, (∏ i, w (σ i)) * (f₀ (σ 0) * f₁ (σ 1) * f₂ (σ 2) * f₃ (σ 3)) =
      (∑ s, w s * f₀ s) * (∑ s, w s * f₁ s) * (∑ s, w s * f₂ s) * (∑ s, w s * f₃ s) := by
  simpa [Fin.prod_univ_four] using draw_prod w ![f₀, f₁, f₂, f₃]

private theorem mixed_same {V : Type} [Fintype V] [DecidableEq V] (w : Spin V → ℝ)
    (hw : ∑ s, w s = 1) (x y : V) :
    corrAlgFiniteMixed w Parisi.Main.Pattern.same x y = corrAlgPair w x y ^ 2 := by
  have e : corrAlgFiniteMixed w Parisi.Main.Pattern.same x y =
      ∑ s : Fin 4 → Spin V, (∏ i, w (s i)) *
        (sign (s 0 x) * sign (s 0 y) * (sign (s 1 x) * sign (s 1 y)) * 1 * 1) := by
    unfold corrAlgFiniteMixed
    apply Finset.sum_congr rfl
    intro s _
    simp only [corrAlgTest, corrAlgLabels]
    ring
  rw [e, draw_four w (fun a => sign (a x) * sign (a y)) (fun a => sign (a x) * sign (a y))
    (fun _ => 1) (fun _ => 1)]
  simp only [mul_one, hw, corrAlgPair, pow_two]

private theorem mixed_share {V : Type} [Fintype V] [DecidableEq V] (w : Spin V → ℝ)
    (hw : ∑ s, w s = 1) (x y : V) :
    corrAlgFiniteMixed w Parisi.Main.Pattern.share x y =
      corrAlgPair w x y * corrAlgSite w x * corrAlgSite w y := by
  have e : corrAlgFiniteMixed w Parisi.Main.Pattern.share x y =
      ∑ s : Fin 4 → Spin V, (∏ i, w (s i)) *
        (sign (s 0 x) * sign (s 0 y) * sign (s 1 x) * sign (s 2 y) * 1) := by
    unfold corrAlgFiniteMixed
    apply Finset.sum_congr rfl
    intro s _
    simp only [corrAlgTest, corrAlgLabels]
    ring
  rw [e, draw_four w (fun a => sign (a x) * sign (a y)) (fun a => sign (a x))
    (fun a => sign (a y)) (fun _ => 1)]
  simp only [mul_one, hw, corrAlgPair, corrAlgSite]

private theorem mixed_separate {V : Type} [Fintype V] [DecidableEq V] (w : Spin V → ℝ)
    (x y : V) :
    corrAlgFiniteMixed w Parisi.Main.Pattern.separate x y =
      corrAlgSite w x ^ 2 * corrAlgSite w y ^ 2 := by
  have e : corrAlgFiniteMixed w Parisi.Main.Pattern.separate x y =
      ∑ s : Fin 4 → Spin V, (∏ i, w (s i)) *
        (sign (s 0 x) * sign (s 1 x) * sign (s 2 y) * sign (s 3 y)) := by
    unfold corrAlgFiniteMixed
    apply Finset.sum_congr rfl
    intro s _
    simp only [corrAlgTest, corrAlgLabels]
    ring
  rw [e, draw_four w (fun a => sign (a x)) (fun a => sign (a x)) (fun a => sign (a y))
    (fun a => sign (a y))]
  simp only [corrAlgSite]
  ring

private theorem connected_pointwise {V : Type} [Fintype V] [DecidableEq V] (w : Spin V → ℝ)
    (hw : ∑ s, w s = 1) (x y : V) :
    (corrAlgPair w x y - corrAlgSite w x * corrAlgSite w y) ^ 2 =
      corrAlgFiniteMixed w Parisi.Main.Pattern.same x y -
        2 * corrAlgFiniteMixed w Parisi.Main.Pattern.share x y +
        corrAlgFiniteMixed w Parisi.Main.Pattern.separate x y := by
  rw [mixed_same w hw x y, mixed_share w hw x y, mixed_separate w x y]
  ring

private theorem avg_combo {V : Type} (B : Finset V) (F G H K : V → V → ℝ)
    (h : ∀ x y, F x y = G x y - 2 * H x y + K x y) :
    corrAlgAvg B F = corrAlgAvg B G - 2 * corrAlgAvg B H + corrAlgAvg B K := by
  have hsum : ∑ x ∈ B, ∑ y ∈ B, F x y = ∑ x ∈ B, ∑ y ∈ B, (G x y - 2 * H x y + K x y) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h x y
  unfold corrAlgAvg
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

public theorem corrAlgConnectedWindow : Parisi.corrAlgConnectedWindowStatement := by
  unfold Parisi.corrAlgConnectedWindowStatement
  intro V _ _ w hw B
  exact avg_combo B (fun x y => (corrAlgPair w x y - corrAlgSite w x * corrAlgSite w y) ^ 2)
    (corrAlgFiniteMixed w Parisi.Main.Pattern.same)
    (corrAlgFiniteMixed w Parisi.Main.Pattern.share)
    (corrAlgFiniteMixed w Parisi.Main.Pattern.separate)
    (fun x y => connected_pointwise w hw x y)

end Parisi.CorrelationAlgebra.Proofs
