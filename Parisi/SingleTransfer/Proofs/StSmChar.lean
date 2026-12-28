module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private theorem shift_exponent_split {I : Type} [Fintype I] (a v y : I → ℝ) :
    ((Parisi.Local.lin v (a + y) : ℝ) : ℂ) * Complex.I =
      ((Parisi.Local.lin v a : ℝ) : ℂ) * Complex.I +
        ∑ i, ((0 : ℂ) + ((v i : ℝ) : ℂ) * Complex.I) * ((y i : ℝ) : ℂ) := by
  unfold Parisi.Local.lin
  simp only [Pi.add_apply]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem density_cast_of_exponents {I : Type} [Fintype I] (a : I → ℝ)
    (h0 : Parisi.ST.Sm.Exponents a 0) (y : I → ℝ) :
    ((Parisi.ST.Sm.density a y : ℝ) : ℂ) =
      Complex.exp (-((Parisi.Local.sqNorm a : ℝ) : ℂ) / 2) *
        Complex.exp (∑ i, ((a i : ℝ) : ℂ) * ((y i : ℝ) : ℂ)) := by
  have h := h0.1 y
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero,
    mul_one, Parisi.Local.lin, Finset.sum_const_zero] at h
  exact h

public theorem StSmChar : Parisi.StSmCharStatement := by
  unfold Parisi.StSmCharStatement Parisi.ST.Sm.CharIdentity
  intro hG I _ a hE
  have hExp := hG.2.2.1

  have G : ∀ c : I → ℂ,
      ∫ y : I → ℝ, Complex.exp (∑ i, c i * ((y i : ℝ) : ℂ)) ∂(Parisi.iid I).toMeasure =
        Complex.exp ((∑ i, c i ^ 2) / 2) :=
    fun c => (hExp I c).2
  have Gint : ∀ c : I → ℂ, Integrable
      (fun y : I → ℝ => Complex.exp (∑ i, c i * ((y i : ℝ) : ℂ))) (Parisi.iid I).toMeasure :=
    fun c => (hExp I c).1
  have hdens : ∀ y : I → ℝ, ((Parisi.ST.Sm.density a y : ℝ) : ℂ) =
      Complex.exp (-((Parisi.Local.sqNorm a : ℝ) : ℂ) / 2) *
        Complex.exp (∑ i, ((a i : ℝ) : ℂ) * ((y i : ℝ) : ℂ)) :=
    fun y => density_cast_of_exponents a (hE 0) y

  have hint : Integrable (fun y : I → ℝ => ((Parisi.ST.Sm.density a y : ℝ) : ℂ))
      (Parisi.iid I).toMeasure :=
    ((Gint (fun i => ((a i : ℝ) : ℂ))).const_mul
      (Complex.exp (-((Parisi.Local.sqNorm a : ℝ) : ℂ) / 2))).congr
      (ae_of_all _ fun y => (hdens y).symm)

  have hre : Integrable (Parisi.ST.Sm.density a) (Parisi.iid I).toMeasure := by
    refine hint.re.congr (ae_of_all _ fun y => ?_)
    simp
  refine ⟨hre, fun v => ?_⟩
  have hL : ∫ y : I → ℝ,
      ((Parisi.ST.Sm.density a y : ℝ) : ℂ) *
        Complex.exp (((Parisi.Local.lin v y : ℝ) : ℂ) * Complex.I)
        ∂(Parisi.iid I).toMeasure =
      Complex.exp (-((Parisi.Local.sqNorm a : ℝ) : ℂ) / 2) *
        Complex.exp ((∑ i, (((a i : ℝ) : ℂ) + ((v i : ℝ) : ℂ) * Complex.I) ^ 2) / 2) := by
    simp only [(hE v).1]
    rw [integral_const_mul, G]
  have hR : ∫ y : I → ℝ,
      Complex.exp (((Parisi.Local.lin v (a + y) : ℝ) : ℂ) * Complex.I)
        ∂(Parisi.iid I).toMeasure =
      Complex.exp (((Parisi.Local.lin v a : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((∑ i, ((0 : ℂ) + ((v i : ℝ) : ℂ) * Complex.I) ^ 2) / 2) := by
    simp only [shift_exponent_split, Complex.exp_add]
    rw [integral_const_mul, G]
  rw [hL, hR]
  exact (hE v).2

end Parisi.SingleTransfer.Proofs
