module
public import Parisi.Chaining.Statements.Image

namespace Parisi.Chaining.Proofs

public theorem ChainingTail : Parisi.ChainingTailStatement := by
  intro J T I _ _ P h r hd hT i j t ht
  by_cases hij : h (r i) = h (r j)
  ·
    have h0 : dist i j ^ 2 = 0 := by
      rw [hd i j, hij, sub_self]
      simp [Parisi.Local.sqNorm]
    have hle : P.toMeasure.real {x | t ≤ |x (r i) - x (r j)|} ≤ 1 :=
      MeasureTheory.measureReal_le_one
    rw [h0, mul_zero, div_zero, Real.exp_zero]
    linarith
  ·
    have key := hT (r i) (r j) hij t ht
    rw [← hd i j] at key
    exact key

end Parisi.Chaining.Proofs
