module
public import Parisi.CorrelationAlgebra.Statements.Finite

namespace Parisi.CorrelationAlgebra.Proofs

open Parisi

private theorem replica_four_factor {V : Type} [Fintype V] [DecidableEq V]
    (w : Spin V → ℝ) (f₀ f₁ f₂ f₃ : Spin V → ℝ) :
    ∑ σ : Fin 4 → Spin V, (∏ i, w (σ i)) * (f₀ (σ 0) * f₁ (σ 1) * f₂ (σ 2) * f₃ (σ 3)) =
      (∑ s, w s * f₀ s) * (∑ s, w s * f₁ s) * (∑ s, w s * f₂ s) * (∑ s, w s * f₃ s) := by
  have hprod : ∑ σ : Fin 4 → Spin V, ∏ i, (w (σ i) * ![f₀, f₁, f₂, f₃] i (σ i)) =
      ∏ i : Fin 4, ∑ s, w s * ![f₀, f₁, f₂, f₃] i s :=
    (Fintype.prod_sum (fun (i : Fin 4) (s : Spin V) => w s * ![f₀, f₁, f₂, f₃] i s)).symm
  have hterm : ∀ σ : Fin 4 → Spin V,
      (∏ i, w (σ i)) * (f₀ (σ 0) * f₁ (σ 1) * f₂ (σ 2) * f₃ (σ 3)) =
        ∏ i, (w (σ i) * ![f₀, f₁, f₂, f₃] i (σ i)) := by
    intro σ
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    ring
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), hprod, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]

private theorem corrAlgFiniteMixed_share_eq {V : Type} [Fintype V] [DecidableEq V]
    (w : Spin V → ℝ) (hw : ∑ s, w s = 1) (x y : V) :
    corrAlgFiniteMixed w .share x y = corrAlgPair w x y * corrAlgSite w x * corrAlgSite w y := by
  have hmass : ∑ s, w s * (1 : ℝ) = 1 := by simpa using hw
  calc corrAlgFiniteMixed w .share x y
      = ∑ σ : Fin 4 → Spin V, (∏ i, w (σ i)) *
          ((fun t : Spin V => sign (t x) * sign (t y)) (σ 0) *
            (fun t : Spin V => sign (t x)) (σ 1) *
            (fun t : Spin V => sign (t y)) (σ 2) * (fun _ : Spin V => (1 : ℝ)) (σ 3)) := by
        unfold corrAlgFiniteMixed
        apply Finset.sum_congr rfl
        intro σ _
        simp only [corrAlgTest, corrAlgLabels]
        ring
    _ = (∑ s, w s * (sign (s x) * sign (s y))) * (∑ s, w s * sign (s x)) *
          (∑ s, w s * sign (s y)) * (∑ s, w s * (1 : ℝ)) :=
        replica_four_factor w (fun t => sign (t x) * sign (t y)) (fun t => sign (t x))
          (fun t => sign (t y)) (fun _ => 1)
    _ = corrAlgPair w x y * corrAlgSite w x * corrAlgSite w y := by
        rw [hmass, mul_one]
        rfl

public theorem corrAlgShareWindow : Parisi.corrAlgShareWindowStatement := by
  intro V _ _ w hw B
  have hfun : corrAlgFiniteMixed w .share =
      fun x y => corrAlgPair w x y * corrAlgSite w x * corrAlgSite w y := by
    funext x y
    exact corrAlgFiniteMixed_share_eq w hw x y
  rw [hfun]

end Parisi.CorrelationAlgebra.Proofs
