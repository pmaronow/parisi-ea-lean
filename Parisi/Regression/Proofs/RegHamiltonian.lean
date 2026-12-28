module
public import Parisi.Regression.Statements.Sampling

namespace Parisi.Regression.Proofs

open Parisi Parisi.Local

variable {C : Radius}

private lemma tilt_energy (p : Parameters) (s : RegSite C) (x : RegInput s.U) (σ : Spin s.U) :
    profileEnergy p (cavityProfile s.D.K s.i) x.1 σ + incident p s.D.K s.i x.2 σ =
      amplitudeEnergy (Sum.elim (fun _ => (1 : ℝ)) (fun e => regPlain p s (Sum.inr e)))
        (Sum.elim (regEnv (shiftedPair p.γ (regV p s)) x).2.1
          (regEnv (shiftedPair p.γ (regV p s)) x).1) σ := by
  simp only [profileEnergy, amplitudeEnergy, amplitudes, feature, incident, regPlain,
    regEnv, shiftedPair, regV, regK, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    one_mul, add_mul, Finset.sum_add_distrib]
  ring

private lemma fresh_energy (p : Parameters) (s : RegSite C) (x : RegInput s.U) (σ : Spin s.U) :
    amplitudeEnergy (regShift p s) x.1 σ =
      amplitudeEnergy (Sum.elim (fun _ => (1 : ℝ)) (fun e => regPlain p s (Sum.inr e)))
        (Sum.elim (regEnv (regressedPair p.γ (regV p s)) x).2.1
          (regEnv (regressedPair p.γ (regV p s)) x).1) σ := by
  simp only [amplitudeEnergy, regShift, regPlain, amplitudes, feature, regEnv, regressedPair,
    regV, regK, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul]

public theorem RegHamiltonian : Parisi.RegHamiltonianStatement := by
  intro p C s x
  refine ⟨?_, ?_⟩
  · simp only [regTilt, tiltAt, regPhysical]
    congr 1
    funext σ
    exact tilt_energy p s x σ
  · simp only [regG, regPhysical]
    congr 1
    funext σ
    exact fresh_energy p s x σ

end Parisi.Regression.Proofs
