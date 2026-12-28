module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory Parisi

variable {d : Dim} {L : Side}

private lemma xsLine_zero (y : XsY d L) (j : XsJ d L) : xsLine y j 0 = y := by
  simp [xsLine]

private lemma xsMag_eq_sum (B : Finset (Torus d L)) (hB : xsMassLaw B) (H : XsH d L)
    (j : XsJ d L) :
    xsMag (xsCond B H) j = ∑ c, xsQ B H c * feature c j := by
  have hint : Integrable (fun c : XsSpin d L => feature c j) (xsCond B H).toMeasure :=
    Integrable.of_finite
  unfold xsMag
  rw [integral_fintype hint]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(hB H).2 c, smul_eq_mul]

private lemma xsMag_eq_ratio (B : Finset (Torus d L)) (hB : xsMassLaw B) (H : XsH d L)
    (j : XsJ d L) :
    xsMag (xsCond B H) j =
      (∑ c, xsWeight B H c * feature c j) / xsZ B H := by
  rw [xsMag_eq_sum B hB H j, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold xsQ
  ring

private lemma xsZ_hasDerivAt (B : Finset (Torus d L)) (h : XsH d L) (y : XsY d L)
    (j : XsJ d L)
    (hw : ∀ c, HasDerivAt (fun r => xsWeight B (xsEnergy h (xsLine y j r)) c)
      (xsWeight B (xsEnergy h y) c * feature c j) 0) :
    HasDerivAt (fun r => xsZ B (xsEnergy h (xsLine y j r)))
      (∑ c, xsWeight B (xsEnergy h y) c * feature c j) 0 := by
  unfold xsZ
  exact HasDerivAt.fun_sum (fun c _ => hw c)

private lemma xsQ_value (B : Finset (Torus d L)) (hB : xsMassLaw B) (h : XsH d L)
    (y : XsY d L) (j : XsJ d L) (c : XsSpin d L) :
    (xsWeight B (xsEnergy h y) c * feature c j * xsZ B (xsEnergy h y) -
        xsWeight B (xsEnergy h y) c *
          (∑ c', xsWeight B (xsEnergy h y) c' * feature c' j)) /
      xsZ B (xsEnergy h y) ^ 2 =
    xsQ B (xsEnergy h y) c * (feature c j - xsMag (xsCond B (xsEnergy h y)) j) := by
  have hZne : xsZ B (xsEnergy h y) ≠ 0 := (hB (xsEnergy h y)).1.ne'
  rw [xsMag_eq_ratio B hB (xsEnergy h y) j]
  unfold xsQ
  field_simp

public theorem XsQuotient : Parisi.XsQuotientStatement := by
  intro d L B hB h y j hw
  unfold xsDQ
  intro c
  have hZne : xsZ B (xsEnergy h y) ≠ 0 := (hB (xsEnergy h y)).1.ne'
  have hZ0 : xsZ B (xsEnergy h (xsLine y j 0)) ≠ 0 := by
    rw [xsLine_zero]
    exact hZne
  have hd := (hw c).fun_div (xsZ_hasDerivAt B h y j hw) hZ0
  simp only [xsLine_zero] at hd
  exact hd.congr_deriv (xsQ_value B hB h y j c)

end Parisi.ExchangeScore.Proofs
