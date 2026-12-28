module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

open MeasureTheory

theorem bw_measurable_aux {Ω V : Type} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (H : Ω → Parisi.Spin V → ℝ) (hH : ∀ σ, Measurable fun ω => H ω σ) (τ : Parisi.Spin V) :
    Measurable fun ω => Parisi.Branch.bw (H ω) τ := by
  unfold Parisi.Branch.bw Parisi.partition
  exact (Real.continuous_exp.measurable.comp (hH τ)).div
    (Finset.measurable_sum _ fun σ _ => Real.continuous_exp.measurable.comp (hH σ))

theorem incident_measurable_aux {n : ℕ} (x : Parisi.Branch.Site n) (τ : x.X) :
    Measurable fun g : x.G => x.Y g τ := by
  show Measurable fun g : x.G => Parisi.Local.incident x.d.p x.D.K x.i g τ
  unfold Parisi.Local.incident
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (measurable_pi_apply j)).mul_const _

theorem profile_measurable_aux {n : ℕ} (x : Parisi.Branch.Site n) (σ : x.X) :
    Measurable fun a : x.A => x.U a σ := by
  show Measurable fun a : x.A => Parisi.profileEnergy x.d.p (Parisi.cavityProfile x.D.K x.i) a σ
  unfold Parisi.profileEnergy Parisi.amplitudeEnergy
  exact Finset.measurable_sum _ fun e _ =>
    (measurable_const.mul (measurable_pi_apply e)).mul_const _

theorem site_E_measurable_aux {n : ℕ} (x : Parisi.Branch.Site n) (u : Fin n → x.X) :
    Measurable fun g : x.G => x.E g u := by
  have hph : Measurable fun y : ℝ => Parisi.Local.phase x.d.ω y := by
    unfold Parisi.Local.phase
    fun_prop
  show Measurable fun g : x.G =>
    (↑(x.outsideTest (Parisi.Branch.pad u) - x.center) : ℂ) *
      Parisi.Local.phase x.d.ω (x.Y g (Parisi.Branch.pad u 0))
  exact measurable_const.mul (hph.comp (incident_measurable_aux x (Parisi.Branch.pad u 0)))

public theorem BranchMeasured : Parisi.BranchMeasuredStatement := by
  unfold Parisi.BranchMeasuredStatement
  intro n x
  refine ⟨fun τ => incident_measurable_aux x τ, fun τ => ?_, fun u => site_E_measurable_aux x u⟩
  exact bw_measurable_aux (fun (p : x.A × x.G) (σ : x.X) => x.U p.1 σ + x.Y p.2 σ)
    (fun σ => ((profile_measurable_aux x σ).comp measurable_fst).add
      ((incident_measurable_aux x σ).comp measurable_snd)) τ

end Parisi.Branch.Proofs
