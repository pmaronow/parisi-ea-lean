module
public import Parisi.PinLikelihood.Statements.Images

namespace Parisi.PinLikelihood.Proofs

private theorem unit_lin_eval (hlin : Parisi.plLinRulesStatement) {I : Type} [Fintype I]
    (i : I) (z : I → ℝ) : Parisi.Local.lin (Parisi.plUnit i) z = z i :=
  (hlin I i z z 0 0).1

private theorem scaled_unit_lin_eval (hlin : Parisi.plLinRulesStatement) {I : Type} [Fintype I]
    (a : ℝ) (i : I) (z : I → ℝ) :
    Parisi.Local.lin (a • Parisi.plUnit i) z = a * z i := by
  rw [(hlin I i (Parisi.plUnit i) (Parisi.plUnit i) z a).2.2.2.2.1, unit_lin_eval hlin]

public theorem plPairRowsEval : Parisi.plPairRowsEvalStatement := by
  unfold Parisi.plPairRowsEvalStatement
  intro hlin p d L B
  refine ⟨fun z i => ?_, fun z i => ?_⟩
  · cases i with
    | inl y =>
      simp only [Parisi.plJointRows, Parisi.plJoint, Sum.elim_inl]
      exact unit_lin_eval hlin (Sum.inl y) z
    | inr y =>
      simp only [Parisi.plJointRows, Parisi.plJoint, Sum.elim_inr]
      rfl
  · cases i with
    | inl y =>
      simp only [Parisi.plFreshRows, Parisi.plFresh, Sum.elim_inl]
      exact unit_lin_eval hlin (Sum.inl y) z
    | inr y =>
      simp only [Parisi.plFreshRows, Parisi.plFresh, Sum.elim_inr]
      exact scaled_unit_lin_eval hlin _ (Sum.inr y) z

end Parisi.PinLikelihood.Proofs
