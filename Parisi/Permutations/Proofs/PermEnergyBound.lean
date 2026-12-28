module
public import Parisi.Permutations.Statements.Relabel

namespace Parisi.Permutations.Proofs

private theorem abs_sign_eq_one (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private theorem abs_edgeSign_eq_one {V : Type} (σ : Parisi.Spin V) (s : Sym2 V) :
    |Sym2.lift ⟨fun i j => Parisi.sign (σ i) * Parisi.sign (σ j),
      fun _ _ => mul_comm _ _⟩ s| = 1 := by
  refine Sym2.ind (fun i j => ?_) s
  rw [Sym2.lift_mk]
  simp only
  rw [abs_mul, abs_sign_eq_one, abs_sign_eq_one, mul_one]

private theorem abs_feature_eq_one {V : Type} (σ : Parisi.Spin V) (e : Parisi.Features V) :
    |Parisi.feature σ e| = 1 := by
  rcases e with i | e
  · exact abs_sign_eq_one (σ i)
  · obtain ⟨s, _⟩ := e
    exact abs_edgeSign_eq_one σ s

private theorem measurable_amplitudeEnergy {V : Type} [Fintype V] [DecidableEq V]
    (a : Parisi.Noise V) (σ : Parisi.Spin V) :
    Measurable (fun z : Parisi.Noise V => Parisi.amplitudeEnergy a z σ) := by
  unfold Parisi.amplitudeEnergy
  refine Finset.measurable_fun_sum _ fun e _ => ?_
  have hz : Measurable (fun z : Parisi.Noise V => z e) := measurable_pi_apply e
  exact (hz.const_mul (a e)).mul_const (Parisi.feature σ e)

private theorem abs_amplitudeEnergy_le {V : Type} [Fintype V] [DecidableEq V]
    (a z : Parisi.Noise V) (σ : Parisi.Spin V) :
    |Parisi.amplitudeEnergy a z σ| ≤ ∑ i, |a i| * |z i| := by
  unfold Parisi.amplitudeEnergy
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [abs_mul, abs_mul, abs_feature_eq_one, mul_one]

public theorem PermEnergyBound : Parisi.PermEnergyBoundStatement := by
  unfold Parisi.PermEnergyBoundStatement
  intro V _ _ a
  exact ⟨fun σ => measurable_amplitudeEnergy a σ, fun z σ => abs_amplitudeEnergy_le a z σ⟩

end Parisi.Permutations.Proofs
