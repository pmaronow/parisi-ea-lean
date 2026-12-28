module
public import Parisi.OddIteration.Statements.Free

namespace Parisi.OddIteration.Proofs

open Spatial

public theorem OiFreeStop : Parisi.oiFreeStopStatement := by
  intro hSigns hW hStop d L x k h F N hScal hm hFF hJ hh hBound
  dsimp only [Parisi.oiFree]
  intro i
  dsimp only [Parisi.oiValue, Parisi.oiZ, Parisi.oiFreeLoss]
  have hdisc : 0 ≤ Parisi.oiDiscount d h := ((hSigns x.p d L hScal).2.1 h).1
  have hstop := hStop d hScal x.m h _ hm hh
  have hwt := hW x.p d L i x.n x.m F hScal hFF k
  have hrms : 0 ≤ rms x.p i F := Real.sqrt_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (hBound i) hdisc
  have h2 := mul_le_mul_of_nonneg_right hstop hrms
  have h3 : |Parisi.oiDiscount d h * N.eval x.p i F|
      ≤ eta d * Real.rpow d.val (-(x.m:ℝ)) * rms x.p i F := by
    rw [abs_mul, abs_of_nonneg hdisc]
    linarith
  have h4 := le_mul_of_one_le_left hwt.1 hJ
  rw [one_mul]
  exact le_trans h3 (le_trans hwt.2.1 h4)

end Parisi.OddIteration.Proofs
