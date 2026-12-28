module
public import Parisi.ShiftedFields.Statements.Scalar
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Parisi.ShiftedFields.Proofs

private noncomputable def sfAuxG (y : ℝ) : ℝ := y ^ 2 / 2 - y + Real.log (1 + y)

private lemma sfAuxG_hasDerivAt {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt sfAuxG (y - 1 + 1 / (1 + y)) y := by
  have hpos : (0 : ℝ) < 1 + y := by linarith
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
    have h := (hasDerivAt_pow 2 y).div_const 2
    convert h using 1
    norm_num
  have h2 : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by
    simpa using (hasDerivAt_id' y).const_add 1
  have h3 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y := by
    have h := h2.log hpos.ne'
    simpa using h
  have h4 := (h1.sub (hasDerivAt_id' y)).add h3
  exact h4

private lemma sfAuxG_zero : sfAuxG 0 = 0 := by
  simp [sfAuxG]

private lemma sfAuxG_mono : MonotoneOn sfAuxG (Set.Ici 0) := by
  have hcont : ContinuousOn sfAuxG (Set.Ici 0) :=
    fun y hy => (sfAuxG_hasDerivAt hy).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ sfAuxG (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro y hy
    exact (sfAuxG_hasDerivAt (le_of_lt hy)).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff
  intro y hy
  rw [interior_Ici] at hy
  have hy0 : 0 < y := hy
  rw [(sfAuxG_hasDerivAt hy0.le).deriv]
  have hpos : (0 : ℝ) < 1 + y := by linarith
  have hne : (1 + y) ≠ 0 := hpos.ne'
  have key : y - 1 + 1 / (1 + y) = y ^ 2 / (1 + y) := by
    field_simp
    ring
  rw [key]
  exact div_nonneg (sq_nonneg y) hpos.le

public theorem sfLogBound : Parisi.sfLogBoundStatement := by
  unfold Parisi.sfLogBoundStatement
  intro x hx
  have hmem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_refl 0
  have hxmem : x ∈ Set.Ici (0 : ℝ) := hx
  have hle : sfAuxG 0 ≤ sfAuxG x := sfAuxG_mono hmem hxmem hx
  rw [sfAuxG_zero] at hle
  unfold sfAuxG at hle
  linarith

end Parisi.ShiftedFields.Proofs
