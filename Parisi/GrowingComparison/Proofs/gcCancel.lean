module
public import Parisi.GrowingComparison.Statements.Root

namespace Parisi.GrowingComparison.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem act_convolve_split (s : Torus d L) (v : Vec d L) (x : Torus d L) :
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

private theorem torusK_zero_zero (hr0 : Parisi.Spatial.radius (0 : Torus d L) = 0) :
    torusK d L 0 0 = 0 := by
  have h0 : torusDist (0 : Torus d L) 0 = 0 := hr0
  unfold torusK
  simp [h0]

public theorem gcCancel : Parisi.gcCancelStatement := by
  intro d L hdir hF hsplit σ x
  unfold gcDirection at hdir
  obtain ⟨hr0, -, -⟩ := hdir
  unfold chainFacts at hF
  obtain ⟨h1, -⟩ := hF
  have hrow := congrFun (h1 (unit d L) 0 1 σ) x
  have hrow' : grad d L σ x + torusK d L 0 (unit d L) * phiDiff (unit d L) 0 1 σ x =
      gradHi d L σ x + (Parisi.Spatial.act (Parisi.Spatial.mul (torusK d L) (Parisi.Spatial.low d L))
        (phiDiff (unit d L) 0 1 σ) x + torusK d L 0 (unit d L) * phiDiff (unit d L) 0 1 σ x) := by
    rw [← act_convolve_split]
    exact hrow
  have hs := hsplit σ x
  have hK00 := torusK_zero_zero (d := d) (L := L) hr0
  rw [act_convolve_split, hK00, zero_mul, add_zero]
  linarith
end Parisi.GrowingComparison.Proofs
