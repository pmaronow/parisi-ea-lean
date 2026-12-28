module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.ST

variable {d : Dim} {L : Side}

private lemma st_coord_deriv (Z : Finset (Col d L)) (x y : W d L) (k : ℝ) (e : Col d L)
    (u : ℝ) :
    HasDerivAt (fun r => k * rot Z r x y e)
      (k * (if e ∈ Z then -Real.sin u * x e + Real.cos u * y e else 0)) u := by
  by_cases h : e ∈ Z
  · have h1 := (((Real.hasDerivAt_cos u).mul_const (x e)).add
      ((Real.hasDerivAt_sin u).mul_const (y e))).const_mul k
    simpa [rot, h] using h1
  · simpa [rot, h] using hasDerivAt_const u (k * x e)

private lemma st_energy_value (p : Parameters) (Z : Finset (Col d L)) (x : RoPair d L)
    (u : ℝ) (σ : X d L) :
    ∑ e, amplitudes p (torusK d L) e *
        (if e ∈ Z then -Real.sin u * x.1 e + Real.cos u * x.2 e else 0) * feature σ e
      = roForm (roCoeff p Z) (roSwap Z u x).2 σ := by
  simp only [roForm, roCoeff, Parisi.Local.lin, roSwap, companion]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e ∈ Z
  · simp only [h, ↓reduceIte]
    ring
  · simp only [h, ↓reduceIte]
    ring

public theorem StRoEnergy : Parisi.StRoEnergyStatement := by
  unfold Parisi.StRoEnergyStatement
  intro p d L Z s τ σ x u
  have hfun : (fun r => (Spatial.auxSpin p (torusK d L) (fun _ => s)).hamiltonian
      ((roSwap Z r x).1, τ) σ)
      = fun r => (∑ e, amplitudes p (torusK d L) e * rot Z r x.1 x.2 e * feature σ e)
          + Real.log (Spatial.extra (fun _ => s) τ σ) := by
    funext r
    rfl
  have hsum : HasDerivAt
      (fun r => ∑ e, amplitudes p (torusK d L) e * rot Z r x.1 x.2 e * feature σ e)
      (∑ e, amplitudes p (torusK d L) e *
        (if e ∈ Z then -Real.sin u * x.1 e + Real.cos u * x.2 e else 0) * feature σ e) u := by
    apply HasDerivAt.fun_sum
    intro e _
    have h := st_coord_deriv Z x.1 x.2 (amplitudes p (torusK d L) e * feature σ e) e u
    convert h using 1 <;> first | (funext r; ring) | ring
  have hfinal := hsum.add_const (Real.log (Spatial.extra (fun _ => s) τ σ))
  rw [st_energy_value p Z x u σ] at hfinal
  rw [hfun]
  exact hfinal

end Parisi.SingleTransfer.Proofs
