module
public import Parisi.CorrelationAlgebra.Statements.Finite

namespace Parisi.CorrelationAlgebra.Proofs

open Parisi

private def fin4Equiv (α : Type) : (α × α × α × α) ≃ (Fin 4 → α) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun t := (t 0, t 1, t 2, t 3)
  left_inv _ := rfl
  right_inv t := by
    funext i
    fin_cases i <;> rfl

private theorem sum_fin4 {α : Type} [Fintype α] (F : (Fin 4 → α) → ℝ) :
    ∑ t : Fin 4 → α, F t = ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, F ![a, b, c, d] := by
  rw [← Equiv.sum_comp (fin4Equiv α) F]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem sum_two_mass {V : Type} [Fintype V] [DecidableEq V] (w : Parisi.Spin V → ℝ)
    (hw : ∑ s, w s = 1) : ∑ c : Parisi.Spin V, ∑ d : Parisi.Spin V, w c * w d = 1 := by
  simp only [← Finset.mul_sum, hw, mul_one]

private theorem sum_two_mass_mul {V : Type} [Fintype V] [DecidableEq V] (w : Parisi.Spin V → ℝ)
    (hw : ∑ s, w s = 1) (P : ℝ) :
    ∑ c : Parisi.Spin V, ∑ d : Parisi.Spin V, P * (w c * w d) = P := by
  have h : ∑ c : Parisi.Spin V, ∑ d : Parisi.Spin V, P * (w c * w d) =
      P * ∑ c : Parisi.Spin V, ∑ d : Parisi.Spin V, w c * w d := by
    simp only [Finset.mul_sum]
  rw [h, sum_two_mass w hw, mul_one]

private theorem mixed_same_formula {V : Type} [Fintype V] [DecidableEq V]
    (w : Parisi.Spin V → ℝ) (hw : ∑ s, w s = 1) (x y : V) :
    Parisi.corrAlgFiniteMixed w .same x y =
      ∑ a : Parisi.Spin V, ∑ b : Parisi.Spin V,
        (w a * w b) * ((Parisi.sign (a x) * Parisi.sign (b x)) *
          (Parisi.sign (a y) * Parisi.sign (b y))) := by
  unfold Parisi.corrAlgFiniteMixed
  rw [sum_fin4]
  have hterm : ∀ a b c d : Parisi.Spin V,
      (∏ i : Fin 4, w (![a, b, c, d] i)) * Parisi.corrAlgTest .same x y ![a, b, c, d] =
        ((w a * w b) * ((Parisi.sign (a x) * Parisi.sign (b x)) *
          (Parisi.sign (a y) * Parisi.sign (b y)))) * (w c * w d) := by
    intro a b c d
    simp [Fin.prod_univ_four, Parisi.corrAlgTest, Parisi.corrAlgLabels]
    ring
  simp only [hterm, sum_two_mass_mul w hw]

private theorem pair_sq_formula {V : Type} [Fintype V] [DecidableEq V]
    (w : Parisi.Spin V → ℝ) (x y : V) :
    Parisi.corrAlgPair w x y ^ 2 =
      ∑ a : Parisi.Spin V, ∑ b : Parisi.Spin V,
        (w a * w b) * ((Parisi.sign (a x) * Parisi.sign (b x)) *
          (Parisi.sign (a y) * Parisi.sign (b y))) := by
  unfold Parisi.corrAlgPair
  rw [pow_two, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem mixed_same_eq_pair_sq {V : Type} [Fintype V] [DecidableEq V]
    (w : Parisi.Spin V → ℝ) (hw : ∑ s, w s = 1) :
    Parisi.corrAlgFiniteMixed w .same = fun x y => Parisi.corrAlgPair w x y ^ 2 := by
  funext x y
  rw [mixed_same_formula w hw x y, pair_sq_formula w x y]

public theorem corrAlgSameWindow : Parisi.corrAlgSameWindowStatement := by
  intro V _ _ w hw B
  rw [mixed_same_eq_pair_sq w hw]

end Parisi.CorrelationAlgebra.Proofs
