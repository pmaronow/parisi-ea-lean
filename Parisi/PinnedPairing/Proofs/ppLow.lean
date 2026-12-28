module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

open Parisi

variable {d : Dim} {L : Side}

private theorem pp_torusK_zero_zero : torusK d L 0 0 = 0 := by
  have h0 : torusDist (0 : Torus d L) 0 = 0 := by
    simp [torusDist]
  unfold torusK
  simp [h0]

private theorem pp_act_convolve (s : Torus d L) (v : Parisi.Spatial.Vec d L) (x : Torus d L) :
    Parisi.Spatial.act (Parisi.Spatial.convolve s) v x =
      Parisi.Spatial.act (Parisi.Spatial.mul (torusK d L) (Parisi.Spatial.low d L)) v x
        + torusK d L 0 s * v x := by
  have hc : ∀ y, (Parisi.Spatial.convolve s false) x y =
      Parisi.Spatial.mul (torusK d L) (Parisi.Spatial.low d L) x y
        + torusK d L 0 s * Parisi.Spatial.identity d L x y := fun y => rfl
  unfold Parisi.Spatial.act
  simp only [hc, add_mul, Finset.sum_add_distrib]
  congr 1
  simp [Parisi.Spatial.identity, mul_ite, Finset.sum_ite_eq, Finset.mem_univ]

private theorem pp_act_low (v : Parisi.Spatial.Vec d L) (x : Torus d L) :
    Parisi.Spatial.act (Parisi.Spatial.low d L) v x =
      v x - Parisi.Spatial.act (Parisi.Spatial.high d L) v x := by
  unfold Parisi.Spatial.act Parisi.Spatial.low
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp [Parisi.Spatial.identity, ite_mul, Finset.sum_ite_eq]

public theorem ppLow : Parisi.ppLowStatement := by
  unfold Parisi.ppLowStatement
  intro d L hF
  unfold Parisi.Spatial.chainFacts at hF
  obtain ⟨h1, -⟩ := hF
  refine ⟨?_, fun σ => ?_⟩
  · funext x y
    show Parisi.Spatial.mul (torusK d L) (Parisi.Spatial.low d L) x y
        + torusK d L 0 0 * Parisi.Spatial.identity d L x y
        = Parisi.Spatial.mul (torusK d L) (Parisi.Spatial.low d L) x y
    rw [pp_torusK_zero_zero, zero_mul, add_zero]
  · funext x
    have hrow := congrFun (h1 (Parisi.Spatial.unit d L) 0 1 σ) x
    rw [Pi.add_apply, pp_act_convolve] at hrow
    have h2 : Parisi.Spatial.row (Parisi.Spatial.unit d L) 0 1 σ x =
        Parisi.Spatial.grad d L σ x
          + torusK d L 0 (Parisi.Spatial.unit d L)
            * Parisi.Spatial.phiDiff (Parisi.Spatial.unit d L) 0 1 σ x := rfl
    have h3 : Parisi.Spatial.highField (Parisi.Spatial.unit d L) 0 1 σ x =
        Parisi.Spatial.act (Parisi.Spatial.high d L) (Parisi.Spatial.grad d L σ) x := rfl
    have hz : Parisi.Spatial.act (Parisi.Spatial.convolve (0 : Torus d L))
        (Parisi.Spatial.phiDiff (Parisi.Spatial.unit d L) 0 1 σ) x =
        Parisi.Spatial.act (Parisi.Spatial.mul (torusK d L) (Parisi.Spatial.low d L))
          (Parisi.Spatial.phiDiff (Parisi.Spatial.unit d L) 0 1 σ) x := by
      rw [pp_act_convolve, pp_torusK_zero_zero, zero_mul, add_zero]
    rw [hz]
    show Parisi.Spatial.act (Parisi.Spatial.low d L) (Parisi.Spatial.grad d L σ) x = _
    rw [pp_act_low]
    linarith

end Parisi.PinnedPairing.Proofs
