module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

public theorem StSmSupport : Parisi.StSmSupportStatement := by
  intro d L Z θ f hs _hmeas _hbdd huses
  have hne : Real.sin θ ≠ 0 := hs.ne'
  have key : Real.sin θ * (Real.cos θ / Real.sin θ) = Real.cos θ := by
    field_simp
  refine ⟨?_, ?_⟩
  · intro w v hwv
    funext σ
    simp only [Parisi.ST.stSmooth]
    congr 1
    funext y
    refine congrFun (huses _ _ ?_) σ
    intro i hi
    simp [Parisi.ST.rot, hi, hwv i hi]
  · intro w σ h y
    simp only [Parisi.ST.Sm.slice]
    refine congrFun (huses _ _ ?_) σ
    intro i hi
    simp only [Parisi.ST.rot, hi, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Parisi.ST.Sm.ratio]
    linear_combination (-(h i)) * key

end Parisi.SingleTransfer.Proofs
