module
public import Parisi.PeriodicCompactness.Statements.Coordinates

namespace Parisi.PeriodicCompactness.Proofs

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma pcScale_var_pos (p : Parameters) (d : Dim) :
    0 < p.t / (2 * (d.val : ℝ)) := by
  have hd : (0 : ℝ) < (d.val : ℝ) := by
    exact_mod_cast d.property
  exact div_pos p.ht (by positivity)

private lemma pcScale_coupling_sq (p : Parameters) (d : Dim) :
    coupling p d ^ 2 = p.t / (2 * (d.val : ℝ)) := by
  unfold coupling
  exact Real.sq_sqrt (pcScale_var_pos p d).le

private lemma pcScale_den_eq (p : Parameters) (d : Dim) :
    NNReal.mk (coupling p d ^ 2) (sq_nonneg _) =
      (p.t / (2 * (d.val : ℝ))).toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_mk, Real.coe_toNNReal _ (pcScale_var_pos p d).le,
    pcScale_coupling_sq]

private lemma pcScale_toNNReal_ne_zero (p : Parameters) (d : Dim) :
    (p.t / (2 * (d.val : ℝ))).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (pcScale_var_pos p d)).ne'

public theorem pcScaleLaw : Parisi.pcScaleLawStatement := by
  intro p d
  rw [gaussianReal_map_div_const, zero_div, pcScale_den_eq,
    div_self (pcScale_toNNReal_ne_zero p d)]

end Parisi.PeriodicCompactness.Proofs
