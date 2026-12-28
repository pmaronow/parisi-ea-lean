module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem low_mul_torusK_comm {d : Dim} {L : Side} (hS : SpectrumFacts d L) :
    mul (low d L) (torusK d L) = mul (torusK d L) (low d L) := by
  have hQ : IsProjection (low d L) := hS.2.2.2.2.1
  exact hQ.2.2.2.2.2

private theorem convolve_zero_eq {d : Dim} {L : Side} (hK : Parisi.LCKernelStatement) :
    convolve (0 : Torus d L) = mul (torusK d L) (low d L) := by
  have hV : ValidProfile (torusK d L) := (hK (d := d) (L := L)).1
  have h0 : torusK d L 0 0 = 0 := hV.2.2 0
  funext x y
  simp [convolve, h0]

public theorem LCLowStep : Parisi.LCLowStepStatement := by
  intro hAM _ hK hKD d L hS
  have hKQ := low_mul_torusK_comm hS
  have hC := convolve_zero_eq (d := d) (L := L) hK
  refine ⟨?_, ?_⟩
  · intro s a b σ
    have hraw : raw s a b σ = act (torusK d L) (phiDiff s a b σ) := hKD s (u σ a b)
    have e2 : act (low d L) (act (torusK d L) (phiDiff s a b σ)) =
        act (mul (low d L) (torusK d L)) (phiDiff s a b σ) := (hAM _ _ _).symm
    rw [hraw, e2, hKQ]
  · intro σ
    have hg : raw (unit d L) 0 1 σ = act (torusK d L) (phiDiff (unit d L) 0 1 σ) :=
      hKD (unit d L) (u σ 0 1)
    have e2 : act (low d L) (act (torusK d L) (phiDiff (unit d L) 0 1 σ)) =
        act (mul (low d L) (torusK d L)) (phiDiff (unit d L) 0 1 σ) := (hAM _ _ _).symm
    show act (low d L) (raw (unit d L) 0 1 σ) =
      act (convolve (0 : Torus d L)) (phiDiff (unit d L) 0 1 σ)
    rw [hg, hC, e2, hKQ]

end Parisi.LocalChain.Proofs

public theorem Parisi.LCLowStep : Parisi.LCLowStepStatement := Parisi.LocalChain.Proofs.LCLowStep
