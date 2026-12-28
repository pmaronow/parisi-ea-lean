module
public import Parisi.CorrelationAlgebra.Statements.Expectations

namespace Parisi.CorrelationAlgebra.Proofs

open MeasureTheory

variable {V : Type}

private theorem abs_sign_eq_one (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private theorem measurable_sign : Measurable (Parisi.sign : Bool → ℝ) :=
  Measurable.of_discrete

private theorem measurable_spin_coord (i : ℕ) (x : V) :
    Measurable (fun s : ℕ → Parisi.Spin V => s i x) :=
  (measurable_pi_apply x).comp (measurable_pi_apply i)

private theorem measurable_u (i j : ℕ) (x : V) :
    Measurable (fun s : ℕ → Parisi.Spin V => Parisi.u s i j x) :=
  (measurable_sign.comp (measurable_spin_coord i x)).mul
    (measurable_sign.comp (measurable_spin_coord j x))

private theorem abs_u_eq_one (i j : ℕ) (x : V) (s : ℕ → Parisi.Spin V) :
    |Parisi.u s i j x| = 1 := by
  simp [Parisi.u, abs_mul, abs_sign_eq_one]

private theorem measurable_product (x y : V) (c : Parisi.Main.Pattern) :
    Measurable (Parisi.corrAlgProduct x y c) :=
  (measurable_u 0 1 x).mul (measurable_u c.labels.1 c.labels.2 y)

private theorem norm_product_eq_one (x y : V) (c : Parisi.Main.Pattern)
    (s : ℕ → Parisi.Spin V) :
    ‖Parisi.corrAlgProduct x y c s‖ = 1 := by
  rw [Real.norm_eq_abs]
  show |Parisi.u s 0 1 x * Parisi.u s c.labels.1 c.labels.2 y| = 1
  rw [abs_mul, abs_u_eq_one, abs_u_eq_one, one_mul]

private theorem integrable_product (x y : V) (c : Parisi.Main.Pattern) (G : Parisi.Law (Parisi.Spin V)) :
    Integrable (Parisi.corrAlgProduct x y c) (Parisi.replicas G).toMeasure :=
  Integrable.of_bound (measurable_product x y c).aestronglyMeasurable 1
    (ae_of_all _ fun s => le_of_eq (norm_product_eq_one x y c s))

private theorem abs_inner_le_one (x y : V) (c : Parisi.Main.Pattern) (G : Parisi.Law (Parisi.Spin V)) :
    |Parisi.corrAlgInner G x y c| ≤ 1 := by
  unfold Parisi.corrAlgInner
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := (Parisi.replicas G).toMeasure) (C := 1)
    (ae_of_all _ fun s => le_of_eq (norm_product_eq_one x y c s))
  rw [one_mul, probReal_univ] at h
  exact h

public theorem corrAlgReplicaTest : Parisi.corrAlgReplicaTestStatement := by
  intro V _ x y c
  exact ⟨measurable_product x y c, fun G =>
    ⟨integrable_product x y c G, abs_inner_le_one x y c G⟩⟩

end Parisi.CorrelationAlgebra.Proofs
