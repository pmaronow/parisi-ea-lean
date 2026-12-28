module
public import Parisi.CorrelationAlgebra.Statements.Finite

namespace Parisi.CorrelationAlgebra.Proofs

open Parisi

private theorem sum_four_draws {V : Type} [Fintype V] [DecidableEq V]
    (g₀ g₁ g₂ g₃ : Spin V → ℝ) :
    ∑ s : Fin 4 → Spin V, g₀ (s 0) * g₁ (s 1) * g₂ (s 2) * g₃ (s 3) =
      (∑ a, g₀ a) * (∑ a, g₁ a) * (∑ a, g₂ a) * (∑ a, g₃ a) := by
  have h := Fintype.prod_sum (fun (i : Fin 4) (a : Spin V) => ![g₀, g₁, g₂, g₃] i a)
  simp only [Fin.prod_univ_four] at h
  simpa using h.symm

private theorem separate_mixed_eq {V : Type} [Fintype V] [DecidableEq V]
    (w : Spin V → ℝ) (x y : V) :
    corrAlgFiniteMixed w .separate x y = corrAlgSite w x ^ 2 * corrAlgSite w y ^ 2 := by
  have hterm : corrAlgFiniteMixed w .separate x y =
      ∑ s : Fin 4 → Spin V,
        (w (s 0) * sign (s 0 x)) * (w (s 1) * sign (s 1 x)) *
          (w (s 2) * sign (s 2 y)) * (w (s 3) * sign (s 3 y)) := by
    unfold corrAlgFiniteMixed
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [corrAlgTest, corrAlgLabels, Fin.prod_univ_four]
    ring
  rw [hterm, sum_four_draws (fun a => w a * sign (a x)) (fun a => w a * sign (a x))
    (fun a => w a * sign (a y)) (fun a => w a * sign (a y))]
  unfold corrAlgSite
  ring

public theorem corrAlgSeparateWindow : Parisi.corrAlgSeparateWindowStatement := by
  intro V _ _ w B
  simp only [corrAlgAvg, separate_mixed_eq]

end Parisi.CorrelationAlgebra.Proofs
