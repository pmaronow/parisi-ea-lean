module
public import Parisi.ComparisonRecursion.Statements.Positive

namespace Parisi.ComparisonRecursion.Proofs

private lemma one_le_dim_real (d : Dim) : (1:ℝ) ≤ (d.val : ℝ) := by
  exact_mod_cast d.pos

private lemma budget_nonneg_iter (d : Dim) (C : ℝ) (m : ℕ) :
    0 ≤ Parisi.Spatial.budget d C m :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma crH_nonneg_iter (d : Dim) (K : ℝ) (m : ℕ) :
    0 ≤ Parisi.crH d K m :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma budget_mono_iter (d : Dim) (m : ℕ) (D K : ℝ) (hDK : D ≤ K) :
    Parisi.Spatial.budget d D m ≤ Parisi.Spatial.budget d K m := by
  unfold Parisi.Spatial.budget
  apply Real.rpow_le_rpow_of_exponent_le (one_le_dim_real d)
  gcongr

public theorem CRIterationError : Parisi.CRIterationErrorStatement := by
  unfold Parisi.CRIterationErrorStatement
  intro d m K D h hDK he0 he1 hh
  have hBD : 0 ≤ Parisi.Spatial.budget d D m := budget_nonneg_iter d D m
  have hBK : 0 ≤ Parisi.Spatial.budget d K m := budget_nonneg_iter d K m
  have hH : 0 ≤ Parisi.crH d K m := crH_nonneg_iter d K m
  have hmono : Parisi.Spatial.budget d D m ≤ Parisi.Spatial.budget d K m :=
    budget_mono_iter d m D K hDK
  refine ⟨hmono, ?_⟩
  have hcoef : 0 ≤ Parisi.Spatial.budget d D m * Parisi.Spatial.eta d :=
    mul_nonneg hBD he0
  have h1 : Parisi.Spatial.budget d D m * Parisi.Spatial.eta d * h ≤
      Parisi.Spatial.budget d D m * Parisi.Spatial.eta d *
        (Parisi.Spatial.budget d K m * Parisi.crH d K m) :=
    mul_le_mul_of_nonneg_left hh hcoef
  have h2 : Parisi.Spatial.budget d D m * Parisi.Spatial.eta d ≤
      Parisi.Spatial.budget d K m := by
    calc Parisi.Spatial.budget d D m * Parisi.Spatial.eta d
        ≤ Parisi.Spatial.budget d D m * 1 := mul_le_mul_of_nonneg_left he1 hBD
      _ = Parisi.Spatial.budget d D m := mul_one _
      _ ≤ Parisi.Spatial.budget d K m := hmono
  have h3 : Parisi.Spatial.budget d D m * Parisi.Spatial.eta d *
        (Parisi.Spatial.budget d K m * Parisi.crH d K m) ≤
      Parisi.Spatial.budget d K m * (Parisi.Spatial.budget d K m * Parisi.crH d K m) :=
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hBK hH)
  calc Parisi.Spatial.budget d D m * Parisi.Spatial.eta d * h
      ≤ Parisi.Spatial.budget d D m * Parisi.Spatial.eta d *
          (Parisi.Spatial.budget d K m * Parisi.crH d K m) := h1
    _ ≤ Parisi.Spatial.budget d K m * (Parisi.Spatial.budget d K m * Parisi.crH d K m) := h3
    _ = Parisi.Spatial.budget d K m ^ 2 * Parisi.crH d K m := by ring

end Parisi.ComparisonRecursion.Proofs
