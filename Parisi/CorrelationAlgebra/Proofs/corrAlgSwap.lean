module
public import Parisi.CorrelationAlgebra.Statements.Finite

namespace Parisi.CorrelationAlgebra.Proofs

open Parisi Parisi.Main

private theorem sum_reindex_fin4 {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (f : (Fin 4 → Ω) → ℝ) (e : Fin 4 ≃ Fin 4) :
    ∑ σ : Fin 4 → Ω, (∏ i, w (σ i)) * f (σ ∘ e) =
      ∑ σ : Fin 4 → Ω, (∏ i, w (σ i)) * f σ := by
  let E : (Fin 4 → Ω) ≃ (Fin 4 → Ω) :=
    { toFun := fun σ => σ ∘ e
      invFun := fun σ => σ ∘ e.symm
      left_inv := fun σ => by funext i; simp
      right_inv := fun σ => by funext i; simp }
  calc ∑ σ : Fin 4 → Ω, (∏ i, w (σ i)) * f (σ ∘ e)
      = ∑ σ : Fin 4 → Ω, (∏ i, w (E σ i)) * f (E σ) := by
        apply Finset.sum_congr rfl
        intro σ _
        change (∏ i, w (σ i)) * f (σ ∘ e) = (∏ i, w (σ (e i))) * f (σ ∘ e)
        rw [e.prod_comp (fun i => w (σ i))]
    _ = ∑ σ : Fin 4 → Ω, (∏ i, w (σ i)) * f σ :=
        E.sum_comp (fun σ => (∏ i, w (σ i)) * f σ)

private theorem swap_test_same {V : Type} (x y : V) (s : Fin 4 → Spin V) :
    corrAlgTest Pattern.same x y s =
      corrAlgTest Pattern.same y x (s ∘ Equiv.refl (Fin 4)) := by
  simp only [corrAlgTest, corrAlgLabels, Function.comp_apply, Equiv.refl_apply]
  ring

private theorem swap_test_share {V : Type} (x y : V) (s : Fin 4 → Spin V) :
    corrAlgTest Pattern.share x y s =
      corrAlgTest Pattern.share y x (s ∘ Equiv.swap (1 : Fin 4) 2) := by
  have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := Equiv.swap_apply_left _ _
  have h2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := Equiv.swap_apply_right _ _
  simp only [corrAlgTest, corrAlgLabels, Function.comp_apply, h0, h1, h2]
  ring

private theorem swap_test_separate {V : Type} (x y : V) (s : Fin 4 → Spin V) :
    corrAlgTest Pattern.separate x y s =
      corrAlgTest Pattern.separate y x
        (s ∘ (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)) := by
  have e0 : ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)) 0 = 2 := by decide
  have e1 : ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)) 1 = 3 := by decide
  have e2 : ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)) 2 = 0 := by decide
  have e3 : ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)) 3 = 1 := by decide
  simp only [corrAlgTest, corrAlgLabels, Function.comp_apply, e0, e1, e2, e3]
  ring

private theorem corrAlgFiniteMixed_swap_of_perm {V : Type} [Fintype V] [DecidableEq V]
    (w : Spin V → ℝ) (c : Pattern) (x y : V) (e : Fin 4 ≃ Fin 4)
    (h : ∀ s : Fin 4 → Spin V, corrAlgTest c x y s = corrAlgTest c y x (s ∘ e)) :
    corrAlgFiniteMixed w c x y = corrAlgFiniteMixed w c y x := by
  unfold corrAlgFiniteMixed
  simp only [h]
  exact sum_reindex_fin4 w (corrAlgTest c y x) e

public theorem corrAlgSwap : Parisi.corrAlgSwapStatement := by
  unfold Parisi.corrAlgSwapStatement
  intro V _ _ w c x y
  cases c with
  | same =>
    exact corrAlgFiniteMixed_swap_of_perm w Pattern.same x y (Equiv.refl (Fin 4))
      (swap_test_same x y)
  | share =>
    exact corrAlgFiniteMixed_swap_of_perm w Pattern.share x y (Equiv.swap (1 : Fin 4) 2)
      (swap_test_share x y)
  | separate =>
    exact corrAlgFiniteMixed_swap_of_perm w Pattern.separate x y
      ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3))
      (swap_test_separate x y)

end Parisi.CorrelationAlgebra.Proofs
