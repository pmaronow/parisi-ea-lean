module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

private theorem sensAxis_split {V : Type} [Fintype V] [DecidableEq V]
    (a z : Noise V) (j : Features V) (σ : Spin V) (y : ℝ) :
    amplitudeEnergy a (Function.update z j y) σ =
      (∑ e ∈ Finset.univ.erase j, a e * z e * feature σ e) + (a j * feature σ j) * y := by
  unfold amplitudeEnergy
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hs : ∑ e ∈ Finset.univ.erase j, a e * Function.update z j y e * feature σ e =
      ∑ e ∈ Finset.univ.erase j, a e * z e * feature σ e :=
    Finset.sum_congr rfl (fun e he => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)])
  rw [hs, Function.update_self]
  ring

public theorem SensAxis : Parisi.SensAxisStatement := by
  intro V _ _ a z j σ x
  have hfun : (fun y => amplitudeEnergy a (Function.update z j y) σ) =
      fun y => (∑ e ∈ Finset.univ.erase j, a e * z e * feature σ e) + (a j * feature σ j) * y := by
    funext y
    exact sensAxis_split a z j σ y
  rw [hfun]
  have h := ((hasDerivAt_id' x).const_mul (a j * feature σ j)).const_add
    (∑ e ∈ Finset.univ.erase j, a e * z e * feature σ e)
  convert h using 1
  rw [mul_one]

end Parisi.Sensitivity.Proofs
