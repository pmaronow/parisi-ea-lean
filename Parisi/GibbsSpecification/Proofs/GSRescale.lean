module
public import Parisi.GibbsSpecification.Statements.Projection

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory ProbabilityTheory Set
open scoped Classical

private lemma gsRescale_nn_quot (p : Parameters) (d : Dim)
    (hv : 0 < p.t / (2 * (d.val : ℝ))) :
    (p.t / (2 * (d.val : ℝ))).toNNReal / NNReal.mk (coupling p d ^ 2) (sq_nonneg _) = 1 := by
  have hsq : coupling p d ^ 2 = p.t / (2 * (d.val : ℝ)) := Real.sq_sqrt hv.le
  have hNN : NNReal.mk (coupling p d ^ 2) (sq_nonneg _) = (p.t / (2 * (d.val : ℝ))).toNNReal :=
    NNReal.eq (hsq.trans (Real.coe_toNNReal _ hv.le).symm)
  rw [hNN]
  exact div_self (Real.toNNReal_pos.mpr hv).ne'

private lemma gsRescale_var_pos (p : Parameters) (d : Dim) :
    0 < p.t / (2 * (d.val : ℝ)) := by
  have hd : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
  exact div_pos p.ht (mul_pos two_pos hd)

private lemma gsRescale_none (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V]
    (e : Axis d → V) (x : V) :
    (gsColumn p e (.inr x)).map (fun u : ℝ => u) = gsPublicColumn p d none :=
  Measure.map_id'

private lemma gsRescale_some (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V]
    (e : Axis d → V) (b : SpinGlass.Bond V) (i : Axis d)
    (hb : b.val ∈ range (gsPair e)) (hcol : gsColumn p e (.inl b) =
      if b.val ∈ range (gsPair e) then
        gaussianReal 0 (p.t / (2 * (d.val : ℝ))).toNNReal else Measure.dirac 0) :
    (gsColumn p e (.inl b)).map (fun u : ℝ => u / coupling p d) = gsPublicColumn p d (some i) := by
  simp only [hcol, hb, ↓reduceIte]
  rw [gaussianReal_map_div_const, zero_div, gsRescale_nn_quot p d (gsRescale_var_pos p d)]
  rfl

public theorem GSRescale : Parisi.GSRescaleStatement := by
  intro hD hV p d V _ e h a
  rcases a with ⟨x, _ | i⟩
  · exact gsRescale_none p d V e x
  · have hb : (gsBond e h x i).val ∈ range (gsPair e) := ⟨(x, i), rfl⟩
    exact gsRescale_some p d V e (gsBond e h x i) i hb (hV hD p d V e (gsBond e h x i))

end Parisi.GibbsSpecification.Proofs

public theorem Parisi.GSRescale : Parisi.GSRescaleStatement :=
  Parisi.GibbsSpecification.Proofs.GSRescale
