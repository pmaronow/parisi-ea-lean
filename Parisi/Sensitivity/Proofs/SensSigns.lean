module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

private theorem abs_sign_eq_one (s : Bool) : |Parisi.sign s| = 1 := by
  cases s <;> simp [Parisi.sign]

private theorem abs_edgeSign_eq_one {V : Type} (σ : Parisi.Spin V) (e : Parisi.Edge V) :
    |Parisi.edgeSign σ e| = 1 := by
  rcases e with ⟨s, -⟩
  induction s using Sym2.ind with
  | h i j =>
    unfold Parisi.edgeSign
    rw [Sym2.lift_mk]
    show |Parisi.sign (σ i) * Parisi.sign (σ j)| = 1
    rw [abs_mul, abs_sign_eq_one, abs_sign_eq_one, one_mul]

public theorem SensSigns : Parisi.SensSignsStatement := by
  intro V σ j
  cases j with
  | inl i =>
    unfold Parisi.feature
    exact abs_sign_eq_one (σ i)
  | inr e =>
    unfold Parisi.feature
    exact abs_edgeSign_eq_one σ e

end Parisi.Sensitivity.Proofs
