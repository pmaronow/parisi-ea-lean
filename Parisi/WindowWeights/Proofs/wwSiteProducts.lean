module
public import Parisi.WindowWeights.Statements.Expansion

namespace Parisi.WindowWeights.Proofs

open MeasureTheory

private lemma measurable_sign_bool : Measurable Parisi.sign :=
  measurable_of_finite Parisi.sign

private lemma abs_sign_eq_one (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma measurable_sign_coord {V : Type} (i : ℕ) (x : V) :
    Measurable (fun σ : ℕ → Parisi.Spin V => Parisi.sign (σ i x)) :=
  measurable_sign_bool.comp
    ((measurable_pi_apply x).comp (measurable_pi_apply i))

private lemma measurable_u_site {V : Type} (y : V) :
    Measurable (fun σ : ℕ → Parisi.Spin V => Parisi.u σ 0 1 y) :=
  (measurable_sign_coord 0 y).mul (measurable_sign_coord 1 y)

private lemma abs_u_site {V : Type} (σ : ℕ → Parisi.Spin V) (y : V) :
    |Parisi.u σ 0 1 y| = 1 := by
  simp [Parisi.u, abs_mul, abs_sign_eq_one]

public theorem wwSiteProducts : Parisi.wwSiteProductsStatement := by
  intro V y z
  refine ⟨(measurable_u_site y).mul (measurable_u_site z), fun σ => ?_⟩
  simp [abs_mul, abs_u_site]

end Parisi.WindowWeights.Proofs
