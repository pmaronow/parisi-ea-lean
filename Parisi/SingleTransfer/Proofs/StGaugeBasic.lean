module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

private theorem stg_bool_assoc (a b c : Bool) :
    decide (a = decide (b = c)) = decide (decide (a = b) = c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem stg_bool_invol (a b : Bool) :
    decide (decide (a = b) = b) = a := by
  cases a <;> cases b <;> rfl

private theorem stg_sign_decide (a b : Bool) :
    Parisi.sign (decide (a = b)) = Parisi.sign a * Parisi.sign b := by
  cases a <;> cases b <;> simp [Parisi.sign]

private theorem stg_spin_assoc {V : Type} (τ κ σ : Parisi.Spin V) :
    Parisi.Local.spinProduct τ (Parisi.Local.spinProduct κ σ) =
      Parisi.Local.spinProduct (Parisi.Local.spinProduct τ κ) σ :=
  funext fun i => stg_bool_assoc (τ i) (κ i) (σ i)

private theorem stg_spin_invol {V : Type} (κ : Parisi.Spin V) :
    Function.Involutive (fun σ : Parisi.Spin V => Parisi.Local.spinProduct σ κ) :=
  fun σ => funext fun i => stg_bool_invol (σ i) (κ i)

private theorem stg_edgeSign_mul {V : Type} (τ κ : Parisi.Spin V) (e : Parisi.Edge V) :
    Parisi.edgeSign (Parisi.Local.spinProduct τ κ) e =
      Parisi.edgeSign τ e * Parisi.edgeSign κ e := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | h i j =>
    show Parisi.sign (decide (τ i = κ i)) * Parisi.sign (decide (τ j = κ j)) =
      (Parisi.sign (τ i) * Parisi.sign (τ j)) * (Parisi.sign (κ i) * Parisi.sign (κ j))
    rw [stg_sign_decide, stg_sign_decide]
    ring

private theorem stg_feature_mul {V : Type} (τ κ : Parisi.Spin V) (f : Parisi.Features V) :
    Parisi.feature (Parisi.Local.spinProduct τ κ) f =
      Parisi.feature τ f * Parisi.feature κ f := by
  rcases f with v | e
  · show Parisi.sign (decide (τ v = κ v)) = Parisi.sign (τ v) * Parisi.sign (κ v)
    exact stg_sign_decide (τ v) (κ v)
  · exact stg_edgeSign_mul τ κ e

private theorem stg_gauge_comp {V : Type} (τ κ : Parisi.Spin V) (z : Parisi.Noise V) :
    Parisi.Local.gaugeNoise τ (Parisi.Local.gaugeNoise κ z) =
      Parisi.Local.gaugeNoise (Parisi.Local.spinProduct τ κ) z := by
  funext j
  show Parisi.feature τ j * (Parisi.feature κ j * z j) =
    Parisi.feature (Parisi.Local.spinProduct τ κ) j * z j
  rw [stg_feature_mul]
  ring

private theorem stg_sum_reindex {X : Type} [Fintype X] [DecidableEq X] (κ : Parisi.Spin X)
    (g : Parisi.Spin X → ℝ) :
    ∑ σ, g (Parisi.Local.spinProduct σ κ) = ∑ σ, g σ :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (stg_spin_invol κ)) g

private theorem stg_mean_reindex {X : Type} [Fintype X] [DecidableEq X] (κ : Parisi.Spin X)
    (g : Parisi.Spin X → ℝ) :
    Parisi.mean (fun σ => g (Parisi.Local.spinProduct σ κ)) = Parisi.mean g := by
  unfold Parisi.mean
  rw [stg_sum_reindex κ g]

private theorem stg_mean_abs_le {X : Type} [Fintype X] [Nonempty X] (g : X → ℝ) (B : ℝ)
    (h : ∀ x, |g x| ≤ B) : |Parisi.mean g| ≤ B := by
  have hpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hsum : |∑ x, g x| ≤ Fintype.card X * B := by
    calc |∑ x, g x| ≤ ∑ x, |g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : X, B := Finset.sum_le_sum fun x _ => h x
      _ = Fintype.card X * B := by simp
  unfold Parisi.mean
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  linarith [hsum, mul_comm B (Fintype.card X : ℝ)]

private theorem stg_measurable_gaugeNoise {V : Type} [Fintype V] (τ : Parisi.Spin V) :
    Measurable (Parisi.Local.gaugeNoise τ) :=
  Measurable.of_eval fun j => (measurable_pi_apply j).const_mul _

private theorem stg_measurable_gaugeB {d : Parisi.Dim} {L : Parisi.Side}
    (b : Parisi.ST.W d L → ℝ) (hb : Measurable b) :
    Measurable (Parisi.ST.gaugeB b) := by
  unfold Parisi.ST.gaugeB Parisi.mean
  refine Measurable.div_const ?_ _
  exact Finset.measurable_fun_sum (f := fun (τ : Parisi.Spin (Parisi.Torus d L))
      (w : Parisi.ST.W d L) => b (Parisi.Local.gaugeNoise τ w)) Finset.univ
    fun τ _ => hb.comp (stg_measurable_gaugeNoise τ)

public theorem StGaugeBasic : Parisi.StGaugeBasicStatement := by
  intro d L Z f b hU hBf hS
  unfold Parisi.ST.Sizes at hS
  obtain ⟨hbm, B, hbB⟩ := hS
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro w v hwv
    funext σ
    have hτ : ∀ τ : Parisi.Spin (Parisi.Torus d L),
        f (Parisi.Local.gaugeNoise τ w) = f (Parisi.Local.gaugeNoise τ v) := fun τ =>
      hU _ _ fun i hi => by
        show Parisi.feature τ i * w i = Parisi.feature τ i * v i
        rw [hwv i hi]
    show Parisi.mean (fun τ : Parisi.Spin (Parisi.Torus d L) =>
        f (Parisi.Local.gaugeNoise τ w) (Parisi.Local.spinProduct τ σ)) =
      Parisi.mean (fun τ : Parisi.Spin (Parisi.Torus d L) =>
        f (Parisi.Local.gaugeNoise τ v) (Parisi.Local.spinProduct τ σ))
    congr 1
    funext τ
    exact congrFun (hτ τ) _
  ·
    obtain ⟨B', hB'⟩ := hBf
    refine ⟨B', fun w σ => ?_⟩
    exact stg_mean_abs_le (fun τ : Parisi.Spin (Parisi.Torus d L) =>
      f (Parisi.Local.gaugeNoise τ w) (Parisi.Local.spinProduct τ σ)) B' fun τ => hB' _ _
  ·
    intro τ w σ
    have e1 : (fun ρ : Parisi.Spin (Parisi.Torus d L) =>
        f (Parisi.Local.gaugeNoise ρ (Parisi.Local.gaugeNoise τ w))
          (Parisi.Local.spinProduct ρ (Parisi.Local.spinProduct τ σ))) =
        (fun ρ : Parisi.Spin (Parisi.Torus d L) =>
          f (Parisi.Local.gaugeNoise (Parisi.Local.spinProduct ρ τ) w)
            (Parisi.Local.spinProduct (Parisi.Local.spinProduct ρ τ) σ)) := by
      funext ρ
      rw [stg_gauge_comp, stg_spin_assoc]
    exact (congrArg Parisi.mean e1).trans
      (stg_mean_reindex τ (fun κ : Parisi.Spin (Parisi.Torus d L) =>
        f (Parisi.Local.gaugeNoise κ w) (Parisi.Local.spinProduct κ σ)))
  ·
    refine ⟨stg_measurable_gaugeB b hbm, ⟨B, fun w => ?_⟩, fun τ w => ?_⟩
    · exact stg_mean_abs_le (fun τ' : Parisi.Spin (Parisi.Torus d L) =>
        b (Parisi.Local.gaugeNoise τ' w)) B fun τ' => hbB _
    · have e2 : (fun σ : Parisi.Spin (Parisi.Torus d L) =>
          b (Parisi.Local.gaugeNoise σ (Parisi.Local.gaugeNoise τ w))) =
          (fun σ : Parisi.Spin (Parisi.Torus d L) =>
            b (Parisi.Local.gaugeNoise (Parisi.Local.spinProduct σ τ) w)) := by
        funext σ
        rw [stg_gauge_comp]
      exact (congrArg Parisi.mean e2).trans
        (stg_mean_reindex τ (fun κ : Parisi.Spin (Parisi.Torus d L) =>
          b (Parisi.Local.gaugeNoise κ w)))

end Parisi.SingleTransfer.Proofs
