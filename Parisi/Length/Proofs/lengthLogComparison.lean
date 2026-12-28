module
public import Parisi.Length.Statements.Distance

namespace Parisi.Length.Proofs

open Parisi

private lemma logScale_pos_of_one_lt (d : Dim) (hd : 1 < d) : 0 < Parisi.logScale d := by
  have h1 : 1 < d.val := hd
  have h2 : (1 : ℝ) < (d.val : ℝ) := by exact_mod_cast h1
  unfold Parisi.logScale
  exact Real.rpow_pos_of_pos (Real.log_pos h2) _

private lemma real_comparison (n : ℕ) (hn : 0 < n) (L a : ℝ) (hL : 0 < L) :
    Real.exp (a * L) < (n : ℝ) ↔ a < Real.log (n : ℝ) / L := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [lt_div_iff₀ hL]
  exact (Real.lt_log_iff_exp_lt hn').symm

private lemma finite_case (d : Dim) (hd : 1 < d) (n : ℕ) (hx : (0 : WithTop ℕ) < WithTop.some n)
    (a : ℝ) :
    ((Parisi.scale d a : ℝ) : WithTop ℝ) < (WithTop.some n).map Nat.cast ↔
      (a : WithTop ℝ) < (WithTop.some n).map (fun m : ℕ => Real.log m / Parisi.logScale d) := by
  have hx' : WithTop.some (0 : ℕ) < WithTop.some n := hx
  have hn : 0 < n := WithTop.coe_lt_coe.mp hx'
  simp only [WithTop.map_coe, WithTop.coe_lt_coe]
  unfold Parisi.scale
  exact real_comparison n hn (Parisi.logScale d) a (logScale_pos_of_one_lt d hd)

public theorem lengthLogComparison : Parisi.lengthLogComparisonStatement := by
  intro d hd x
  induction x using WithTop.recTopCoe with
  | top =>
    intro _ a
    rw [WithTop.map_top, WithTop.map_top]
    exact iff_of_true (WithTop.coe_lt_top _) (WithTop.coe_lt_top _)
  | coe n =>
    intro hx a
    exact finite_case d hd n hx a

end Parisi.Length.Proofs
