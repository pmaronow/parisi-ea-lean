module
public import Parisi.AuxPath.Statements.Response

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath

private lemma pairDen_hasDerivAt_aux (m t : ℝ) :
    HasDerivAt (fun r => pairDen m r) ((1 + m) * Real.exp t - (1 - m) * Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun r => (1 + m) * Real.exp r) ((1 + m) * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul (1 + m)
  have h2 : HasDerivAt (fun r => (1 - m) * Real.exp (-r))
      ((1 - m) * (Real.exp (-t) * -1)) t :=
    ((hasDerivAt_neg t).exp).const_mul (1 - m)
  unfold pairDen
  exact (h1.add h2).congr_deriv (by ring)

private lemma pairNum_hasDerivAt_aux (m t : ℝ) :
    HasDerivAt (fun r => (1 + m) * Real.exp r - (1 - m) * Real.exp (-r))
      ((1 + m) * Real.exp t + (1 - m) * Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun r => (1 + m) * Real.exp r) ((1 + m) * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul (1 + m)
  have h2 : HasDerivAt (fun r => (1 - m) * Real.exp (-r))
      ((1 - m) * (Real.exp (-t) * -1)) t :=
    ((hasDerivAt_neg t).exp).const_mul (1 - m)
  exact (h1.sub h2).congr_deriv (by ring)

private lemma log_hasDerivAt_aux (m t c : ℝ) (hc : 0 < c) (hD : 0 < pairDen m t) :
    HasDerivAt (fun r => Real.log (c * pairDen m r)) (pairSlope m t) t := by
  have hf : HasDerivAt (fun r => c * pairDen m r)
      (c * ((1 + m) * Real.exp t - (1 - m) * Real.exp (-t))) t :=
    (pairDen_hasDerivAt_aux m t).const_mul c
  have hne : c * pairDen m t ≠ 0 := (mul_pos hc hD).ne'
  refine (hf.log hne).congr_deriv ?_
  unfold pairSlope
  rw [mul_div_mul_left _ _ hc.ne']

private lemma pairSlope_hasDerivAt_aux (m t : ℝ) (hD : 0 < pairDen m t) :
    HasDerivAt (fun r => pairSlope m r) (1 - pairSlope m t ^ 2) t := by
  have hne : pairDen m t ≠ 0 := hD.ne'
  have hne' : (1 + m) * Real.exp t + (1 - m) * Real.exp (-t) ≠ 0 := hD.ne'
  refine ((pairNum_hasDerivAt_aux m t).div (pairDen_hasDerivAt_aux m t) hne).congr_deriv ?_
  unfold pairSlope pairDen
  field_simp

public theorem auxPathRespDeriv : Parisi.auxPathRespDerivStatement := by
  unfold Parisi.auxPathRespDerivStatement
  intro hR m hm t
  have hD : 0 < pairDen m t := ((hR m hm).2 t).1
  refine ⟨fun c hc => log_hasDerivAt_aux m t c hc hD, ?_⟩
  exact pairSlope_hasDerivAt_aux m t hD

end Parisi.AuxPath.Proofs
