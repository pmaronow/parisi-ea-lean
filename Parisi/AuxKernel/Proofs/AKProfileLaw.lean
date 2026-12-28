module
public import Parisi.AuxKernel.Statements.Fields

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory

private theorem akp_sign_sq (b : Bool) : Parisi.sign b ^ 2 = 1 := by
  cases b <;> simp [Parisi.sign]

private theorem akp_feature_sq {V : Type} (σ : Parisi.Spin V) (j : Parisi.Features V) :
    Parisi.feature σ j ^ 2 = 1 := by
  rcases j with i | e
  · exact akp_sign_sq (σ i)
  · obtain ⟨s, hs⟩ := e
    induction s using Sym2.ind with
    | h i j =>
      show (Parisi.sign (σ i) * Parisi.sign (σ j)) ^ 2 = 1
      rw [mul_pow, akp_sign_sq, akp_sign_sq, one_mul]

private theorem akp_energy_eq (p : Parisi.Parameters) {d : Parisi.Dim} {L : Parisi.Side}
    (K : Parisi.Spatial.Mat d L) (σ : Parisi.Spin (Parisi.Torus d L)) :
    (fun z => Parisi.profileEnergy p K z σ) =
      Parisi.Local.lin (fun e => Parisi.amplitudes p K e * Parisi.feature σ e) := by
  funext z
  unfold Parisi.profileEnergy Parisi.amplitudeEnergy Parisi.Local.lin
  exact Finset.sum_congr rfl fun e _ => by ring

private theorem akp_sqNorm_eq (p : Parisi.Parameters) {d : Parisi.Dim} {L : Parisi.Side}
    (K : Parisi.Spatial.Mat d L) (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.Local.sqNorm (fun e => Parisi.amplitudes p K e * Parisi.feature σ e) =
      Parisi.Local.sqNorm (Parisi.amplitudes p K) := by
  unfold Parisi.Local.sqNorm
  exact Finset.sum_congr rfl fun e _ => by rw [mul_pow, akp_feature_sq, mul_one]

public theorem AKProfileLaw : Parisi.AKProfileLawStatement := by
  intro hg p d L K σ
  have hmeas : Measurable
      (Parisi.Local.lin (fun e => Parisi.amplitudes p K e * Parisi.feature σ e)) := by
    unfold Parisi.Local.lin
    fun_prop
  have hmap := (hg.2.2.2.1 _ (fun e => Parisi.amplitudes p K e * Parisi.feature σ e)
    (fun e => Parisi.amplitudes p K e * Parisi.feature σ e)).1
  rw [akp_sqNorm_eq p K σ] at hmap
  rw [akp_energy_eq p K σ]
  exact ⟨hmeas, hmap⟩

end Parisi.AuxKernel.Proofs
