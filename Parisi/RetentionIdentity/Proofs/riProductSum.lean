module
public import Parisi.RetentionIdentity.Statements.Derivative

namespace Parisi.RetentionIdentity.Proofs

open Parisi Parisi.Local

private theorem riProductSum_scaled_eq {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) :
    scaledPressure p K = fun α =>
      (∑ s : Finset V, bernoulliMass α s * riD p (retained K α s)) / Fintype.card V := by
  funext α
  rfl

private theorem riProductSum_term {V : Type} [Fintype V] [DecidableEq V]
    (hMass : riMassDerivStatement) (hScale : riScaleDerivativeStatement)
    (p : Parameters) (K : Profile V) (hK : ValidProfile K) (a : ℝ) (ha : 0 < a)
    (s : Finset V) :
    HasDerivAt (fun x => bernoulliMass x s * riD p (retained K x s))
      (riSlope a s * riD p (retained K a s) +
        bernoulliMass a s * (-(s.card : ℝ) * correction p (retained K a s) / a)) a :=
  (hMass V a s).mul (hScale p V K hK s a ha)

public theorem riProductSum : Parisi.riProductSumStatement := by
  unfold Parisi.riProductSumStatement
  intro hMass hScale p V _ _ _ K hK a ha
  have hsum : HasDerivAt
      (fun y => ∑ s : Finset V, bernoulliMass y s * riD p (retained K y s))
      (∑ s : Finset V, (riSlope a s * riD p (retained K a s) +
        bernoulliMass a s * (-(s.card : ℝ) * correction p (retained K a s) / a))) a :=
    HasDerivAt.fun_sum (fun s _ => riProductSum_term hMass hScale p K hK a ha s)
  have hdiv : HasDerivAt
      (fun y => (∑ s : Finset V, bernoulliMass y s * riD p (retained K y s)) /
        (Fintype.card V : ℝ))
      ((∑ s : Finset V, (riSlope a s * riD p (retained K a s) +
        bernoulliMass a s * (-(s.card : ℝ) * correction p (retained K a s) / a))) /
          (Fintype.card V : ℝ)) a :=
    hsum.div_const _
  rw [riProductSum_scaled_eq p K]
  refine hdiv.congr_deriv ?_
  rw [Finset.sum_add_distrib, add_div]

end Parisi.RetentionIdentity.Proofs
