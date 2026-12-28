module
public import Parisi.Typical.Statements.Density

namespace Parisi.Typical.Proofs

open MeasureTheory

private lemma contrast_continuous (n : ℕ) (h : C(Parisi.Signed, ℂ)) :
    Continuous (fun R : Parisi.Arr => Parisi.Typical.contrast n h R) := by
  have hc : ∀ j : ℕ, Continuous (fun R : Parisi.Arr => h (R 0 j)) := fun j =>
    h.continuous.comp ((continuous_apply j).comp (continuous_apply 0))
  unfold Parisi.Typical.contrast
  exact (continuous_const.mul (hc n)).sub (continuous_finsetSum _ fun j _ => hc j)

private lemma cov_add_smul_aux {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] (P : Parisi.Law X) (G : X → ℝ) (A B : X → ℂ) (a : ℂ)
    (hG : Continuous G) (hA : Continuous A) (hB : Continuous B) :
    Parisi.Typical.cov P G (fun x => a * A x + B x) =
      a * Parisi.Typical.cov P G A + Parisi.Typical.cov P G B := by
  unfold Parisi.Typical.cov
  have hI : ∀ H : X → ℂ, Continuous H →
      Integrable (fun x => (↑(G x - ∫ y, G y ∂P.toMeasure) : ℂ) * H x) P.toMeasure := by
    intro H hH
    have hc : Continuous (fun x => (↑(G x - ∫ y, G y ∂P.toMeasure) : ℂ) * H x) :=
      (Complex.continuous_ofReal.comp (hG.sub continuous_const)).mul hH
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have key : ∀ x : X,
      (↑(G x - ∫ y, G y ∂P.toMeasure) : ℂ) * (a * A x + B x) =
        a * ((↑(G x - ∫ y, G y ∂P.toMeasure) : ℂ) * A x) +
          (↑(G x - ∫ y, G y ∂P.toMeasure) : ℂ) * B x := fun x => by ring
  simp only [key]
  rw [integral_add ((hI A hA).const_mul a) (hI B hB), integral_const_mul]

public theorem TypicalLinearIntegral : Parisi.TypicalLinearIntegralStatement := by
  intro hUpper hContrast P n g a h k
  have hG : Continuous (fun R : Parisi.Arr => g (Parisi.Typical.upper n R)) :=
    g.continuous.comp (hUpper n)
  have hfun : Parisi.Typical.contrast n (a • h + k) =
      fun R : Parisi.Arr => a * Parisi.Typical.contrast n h R + Parisi.Typical.contrast n k R :=
    funext (hContrast n a h k)
  unfold Parisi.Typical.centered
  rw [hfun]
  exact cov_add_smul_aux P (fun R => g (Parisi.Typical.upper n R))
    (Parisi.Typical.contrast n h) (Parisi.Typical.contrast n k) a hG
    (contrast_continuous n h) (contrast_continuous n k)

end Parisi.Typical.Proofs
