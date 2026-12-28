module
public import Parisi.MomentBound.Statements.Tests
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen

namespace Parisi.MomentBound.Proofs

theorem mb_pow_eq (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (hm : 4 ≤ m) :
    a ^ (2*m-2) = (a ^ (2*m)) ^ (1 - 1 / (m:ℝ)) := by
  have hm4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  have h2 : 2 ≤ 2*m := by omega
  have key : (m:ℝ) * (1 / (m:ℝ)) = 1 := mul_one_div_cancel hm0
  have hexp : ((2*m : ℕ) : ℝ) * (1 - 1 / (m:ℝ)) = ((2*m-2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h2]
    push_cast
    linear_combination (-2:ℝ) * key
  rw [← Real.rpow_natCast_mul ha, hexp, Real.rpow_natCast]

theorem mb_jensen_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) (x : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ i, w i * (x i) ^ q ≤ (∑ i, w i * x i) ^ q := by
  have h := (Real.concaveOn_rpow hq0 hq1).le_map_sum
    (t := Finset.univ) (w := w) (p := x)
    (fun i _ => hw0 i) hw1 (fun i _ => Set.mem_Ici.mpr (hx i))
  simpa [smul_eq_mul] using h

theorem mb_first_abs_pow {d : Dim} {L : Side} (U : Parisi.Spatial.Test d L)
    (hU : Parisi.Spatial.First 2 U) (k : ℕ) :
    Parisi.Spatial.First 2 (fun σ => |U σ| ^ k) := fun σ τ h => by
  show |U σ| ^ k = |U τ| ^ k
  rw [hU σ τ h]

public theorem MbJensen : Parisi.MbJensenStatement := by
  unfold Parisi.MbJensenStatement
  intro p d L i m hL hm U hU
  obtain ⟨w, hw0, hw1, -, hexp⟩ := hL
  have hA : Parisi.Spatial.expect p i ∅ (fun σ => |U σ| ^ (2*m-2))
      = ∑ q, w q * |U (mbFill q)| ^ (2*m-2) :=
    hexp _ (mb_first_abs_pow U hU _)
  have hB : Parisi.Spatial.expect p i ∅ (fun σ => |U σ| ^ (2*m))
      = ∑ q, w q * |U (mbFill q)| ^ (2*m) :=
    hexp _ (mb_first_abs_pow U hU _)
  rw [hA, hB]
  have hm4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hinv0 : 0 ≤ 1 / (m:ℝ) := by positivity
  have hinv1 : 1 / (m:ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hq0 : 0 ≤ 1 - 1 / (m:ℝ) := by linarith
  have hq1 : 1 - 1 / (m:ℝ) ≤ 1 := by linarith
  have hterm : ∀ q, w q * |U (mbFill q)| ^ (2*m-2)
      = w q * (|U (mbFill q)| ^ (2*m)) ^ (1 - 1 / (m:ℝ)) := fun q => by
    rw [mb_pow_eq _ (abs_nonneg _) m hm]
  rw [Finset.sum_congr rfl (fun q _ => hterm q)]
  exact mb_jensen_sum w (fun q => |U (mbFill q)| ^ (2*m)) hw0 hw1
    (fun q => by positivity) (1 - 1 / (m:ℝ)) hq0 hq1

end Parisi.MomentBound.Proofs
