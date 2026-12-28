module
public import Parisi.CorrelationAlgebra.Statements.Finite
import Mathlib.Tactic.Ring

public section
namespace Parisi

private theorem corrAlgPair_comm {V : Type} [Fintype V] [DecidableEq V]
    (w : Spin V → ℝ) (i j : V) : corrAlgPair w i j = corrAlgPair w j i := by
  unfold corrAlgPair
  exact Finset.sum_congr rfl fun s _ => congrArg (w s * ·) (mul_comm _ _)

theorem corrAlgFiniteMoments_of_windows
    (hsame : corrAlgSameWindowStatement) (hshare : corrAlgShareWindowStatement)
    (hsep : corrAlgSeparateWindowStatement) (hswap : corrAlgSwapStatement)
    (hpol : corrAlgPolarizeStatement) : corrAlgFiniteMomentsStatement := by
  intro V _ _ w hw c
  apply hpol V _ _ (hswap V w c)
  · intro i j
    rw [corrAlgPair_comm w i j]
    cases c
    · rfl
    · exact mul_right_comm _ _ _
    · exact mul_comm _ _
  · cases c
    · exact hsame V w hw
    · exact hshare V w hw
    · exact hsep V w

private theorem corrAlgAvg_linear {V : Type} (B : Finset V) (F H K : V → V → ℝ) :
    corrAlgAvg B (fun x y => F x y - 2 * H x y + K x y) =
      corrAlgAvg B F - 2 * corrAlgAvg B H + corrAlgAvg B K := by
  simp only [corrAlgAvg, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem corrAlgFiniteConnected_of_window
    (hconn : corrAlgConnectedWindowStatement) (hswap : corrAlgSwapStatement)
    (hpol : corrAlgPolarizeStatement) : corrAlgFiniteConnectedStatement := by
  intro V _ _ w hw
  apply hpol V (fun i j => (corrAlgPair w i j - corrAlgSite w i * corrAlgSite w j) ^ 2)
    (fun i j => corrAlgFiniteMixed w .same i j - 2 * corrAlgFiniteMixed w .share i j +
      corrAlgFiniteMixed w .separate i j)
  · intro i j
    rw [corrAlgPair_comm w i j, mul_comm (corrAlgSite w i)]
  · intro i j
    rw [hswap V w .same i j, hswap V w .share i j, hswap V w .separate i j]
  · intro B
    exact (hconn V w hw B).trans
      (corrAlgAvg_linear B (corrAlgFiniteMixed w .same) (corrAlgFiniteMixed w .share)
        (corrAlgFiniteMixed w .separate)).symm

end Parisi
