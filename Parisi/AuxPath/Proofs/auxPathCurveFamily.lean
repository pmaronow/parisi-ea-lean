module
public import Parisi.AuxPath.Statements.Walk

namespace Parisi.AuxPath.Proofs

open Spatial

private theorem zero_eq_nextLog {d : Dim} {L : Side} {H : Cube d L → ℝ} {s : ℝ} {j : ℕ}
    {x : Vec d L} {F : Pay d L (j+1)} {b : ℝ}
    (hgood : goodCurve H s j) (hF : ∀ y, allowed (tailPay F y) b) :
    (fun y => curve H s (advance s x y) (tailPay F y) 0) = nextLog H s j x := by
  funext y
  exact (hgood (advance s x y) (tailPay F y) b (hF y)).1

private theorem jet_of_good {d : Dim} {L : Side} {H : Cube d L → ℝ} {s : ℝ} {j : ℕ}
    (hgood : goodCurve H s j) (x : Vec d L) (F : Pay d L j) (b : ℝ) (hF : allowed F b) :
    jet (curve H s x F) (deriv (curve H s x F)) (deriv (deriv (curve H s x F)))
      b (2 * ((j : ℝ) + 1) * b ^ 2) :=
  (hgood x F b hF).2.1

public theorem auxPathCurveFamily : Parisi.auxPathCurveFamilyStatement := by
  unfold Parisi.auxPathCurveFamilyStatement
  intro hmeas hderiv d L H s j hgood x F b hF hFy hm0 hm1 hreg f
  have hb0 : 0 ≤ b := hF.1
  have hc0 : 0 ≤ 2 * ((j : ℝ) + 1) * b ^ 2 := by positivity
  have hzero : (fun y => curve H s (advance s x y) (tailPay F y) 0) = nextLog H s j x :=
    zero_eq_nextLog hgood hFy
  have hjet : ∀ y, jet (curve H s (advance s x y) (tailPay F y))
      (deriv (curve H s (advance s x y) (tailPay F y)))
      (deriv (deriv (curve H s (advance s x y) (tailPay F y))))
      b (2 * ((j : ℝ) + 1) * b ^ 2) :=
    fun y => jet_of_good hgood (advance s x y) (tailPay F y) b (hFy y)
  have hmeasf : ∀ t, Measurable (fun y => curve H s (advance s x y) (tailPay F y) t) :=
    fun t => hmeas d L H s x j F b hF t
  have hdf : ∀ t, Measurable (fun y => deriv (curve H s (advance s x y) (tailPay F y)) t) :=
    hderiv (Vec d L) (fun y => curve H s (advance s x y) (tailPay F y)) hmeasf
      (fun y t => (hjet y t).1)
  have hdd : ∀ t, Measurable (fun y => deriv (deriv (curve H s (advance s x y) (tailPay F y))) t) :=
    hderiv (Vec d L) (fun y t => deriv (curve H s (advance s x y) (tailPay F y)) t) hdf
      (fun y t => (hjet y t).2.1)
  unfold family
  refine ⟨hm0, hm1, hb0, hc0, ?_, ?_, ?_⟩
  · show regular (iid (Torus d L)) (m d (j+1)) (fun y => curve H s (advance s x y) (tailPay F y) 0)
    rw [hzero]
    exact hreg
  · intro t
    exact ⟨hmeasf t, hdf t, hdd t⟩
  · intro y
    exact hjet y

end Parisi.AuxPath.Proofs
