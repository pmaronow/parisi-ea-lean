module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

theorem abs_sign_eq_one_aux (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

theorem abs_edgeSign_eq_one_aux {V : Type} (σ : Parisi.Spin V) (e : Parisi.Edge V) :
    |Parisi.edgeSign σ e| = 1 := by
  rcases e with ⟨s, -⟩
  dsimp only [Parisi.edgeSign]
  induction s
  rename_i i j
  rw [Sym2.lift_mk]
  dsimp only
  rw [abs_mul, abs_sign_eq_one_aux, abs_sign_eq_one_aux, one_mul]

public theorem XsFeature : Parisi.XsFeatureStatement := by
  intro d L c j
  rcases j with i | e
  · show |Parisi.sign (c i)| = 1
    exact abs_sign_eq_one_aux (c i)
  · show |Parisi.edgeSign c e| = 1
    exact abs_edgeSign_eq_one_aux c e

end Parisi.ExchangeScore.Proofs
