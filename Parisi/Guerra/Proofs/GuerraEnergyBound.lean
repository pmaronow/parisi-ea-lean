module
public import Parisi.Guerra.Statements.Pressure

namespace Parisi.Guerra.Proofs

private lemma abs_sign_eq (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma abs_edgeSign_eq {V : Type} [Fintype V] [DecidableEq V]
    (σ : Parisi.Spin V) (e : Parisi.Edge V) : |Parisi.edgeSign σ e| = 1 := by
  have key : ∀ s : Sym2 V,
      |Sym2.lift ⟨fun i j => Parisi.sign (σ i) * Parisi.sign (σ j), fun _ _ => mul_comm _ _⟩ s| = 1 := by
    intro s
    induction s using Sym2.inductionOn with
    | hf i j =>
      show |Parisi.sign (σ i) * Parisi.sign (σ j)| = 1
      rw [abs_mul, abs_sign_eq, abs_sign_eq, mul_one]
  exact key e.val

private lemma energy_abs_le {V : Type} [Fintype V] [DecidableEq V]
    (c : ℝ) (hc : 0 ≤ c) (σ : Parisi.Spin V) (a : Parisi.Edge V → ℝ) (b : V → ℝ) :
    |(∑ e : Parisi.Edge V, c * a e * Parisi.edgeSign σ e) + ∑ i, b i * Parisi.sign (σ i)| ≤
      c * (∑ e : Parisi.Edge V, |a e|) + ∑ i, |b i| := by
  have hE : ∑ e : Parisi.Edge V, |c * a e * Parisi.edgeSign σ e| = ∑ e : Parisi.Edge V, c * |a e| :=
    Finset.sum_congr rfl fun e _ => by
      rw [abs_mul, abs_mul, abs_edgeSign_eq, abs_of_nonneg hc, mul_one]
  have hV : ∑ i, |b i * Parisi.sign (σ i)| = ∑ i, |b i| :=
    Finset.sum_congr rfl fun i _ => by
      rw [abs_mul, abs_sign_eq, mul_one]
  calc |(∑ e : Parisi.Edge V, c * a e * Parisi.edgeSign σ e) + ∑ i, b i * Parisi.sign (σ i)|
      ≤ |∑ e : Parisi.Edge V, c * a e * Parisi.edgeSign σ e| + |∑ i, b i * Parisi.sign (σ i)| :=
        abs_add_le _ _
    _ ≤ (∑ e : Parisi.Edge V, |c * a e * Parisi.edgeSign σ e|) + ∑ i, |b i * Parisi.sign (σ i)| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = c * (∑ e : Parisi.Edge V, |a e|) + ∑ i, |b i| := by
        rw [hE, hV, Finset.mul_sum]

public theorem GuerraEnergyBound : Parisi.GuerraEnergyBoundStatement := by
  intro p V _ _ _ x σ
  unfold Parisi.guerraEnergy Parisi.guerraBound
  exact energy_abs_le _ (Real.sqrt_nonneg _) σ x.2 x.1

end Parisi.Guerra.Proofs
