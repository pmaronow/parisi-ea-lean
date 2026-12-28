module
public import Parisi.Regression.Statements.Sampling

namespace Parisi.Regression.Proofs
open Parisi Parisi.Local

private theorem meas_sumElim {X I J : Type} [MeasurableSpace X] {ζ : X → I → ℝ}
    {η : X → J → ℝ} (hζ : Measurable ζ) (hη : Measurable η) :
    Measurable (fun x => (Sum.elim (ζ x) (η x) : I ⊕ J → ℝ)) := by
  refine Measurable.of_eval fun c => ?_
  cases c with
  | inl i => exact (measurable_pi_apply i).comp hζ
  | inr j => exact (measurable_pi_apply j).comp hη

private theorem meas_amp_eval {X V : Type} [MeasurableSpace X] [Fintype V] [DecidableEq V]
    (a : Noise V) {ζ : X → Noise V} (hζ : Measurable ζ) (σ : Spin V) :
    Measurable (fun x => amplitudeEnergy a (ζ x) σ) := by
  unfold amplitudeEnergy
  refine Finset.measurable_sum _ fun e _ => ?_
  exact (((measurable_pi_apply e).comp hζ).const_mul (a e)).mul_const _

private theorem meas_amp {X V : Type} [MeasurableSpace X] [Fintype V] [DecidableEq V]
    (a : Noise V) {ζ : X → Noise V} (hζ : Measurable ζ) :
    Measurable (fun x => amplitudeEnergy a (ζ x)) :=
  Measurable.of_eval fun σ => meas_amp_eval a hζ σ

private theorem meas_incident_eval {X V : Type} [MeasurableSpace X] [Fintype V]
    [DecidableEq V] (p : Parameters) (K : Profile V) (i : V) {g : X → Outside i → ℝ}
    (hg : Measurable g) (τ : Spin (Outside i)) :
    Measurable (fun x => incident p K i (g x) τ) := by
  unfold incident
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (((measurable_pi_apply j).comp hg).const_mul
    (Real.sqrt (p.t * K i j.val))).mul_const _

private theorem meas_shifted {I : Type} (γ : ℝ) (v : I → ℝ) :
    Measurable (shiftedPair γ v) := by
  show Measurable (fun z : I ⊕ I → ℝ =>
    ((fun j => Real.sqrt γ * z (Sum.inl j) + Real.sqrt (v j) * z (Sum.inr j)),
      (fun j => Real.sqrt (v j) * z (Sum.inr j))))
  refine Measurable.prodMk (Measurable.of_eval fun j => ?_) (Measurable.of_eval fun j => ?_)
  · fun_prop
  · fun_prop

private theorem meas_regressed {I : Type} (γ : ℝ) (v : I → ℝ) :
    Measurable (regressedPair γ v) := by
  show Measurable (fun z : I ⊕ I → ℝ =>
    ((fun j => Real.sqrt (γ + v j) * z (Sum.inl j)),
      (fun j => v j / (γ + v j) * (Real.sqrt (γ + v j) * z (Sum.inl j)) +
        Real.sqrt (γ * v j / (γ + v j)) * z (Sum.inr j))))
  refine Measurable.prodMk (Measurable.of_eval fun j => ?_) (Measurable.of_eval fun j => ?_)
  · fun_prop
  · fun_prop

private theorem meas_physical {C : Radius} (p : Parameters) (s : RegSite C)
    (hB : Measurable (boltzmann (X := Spin s.U))) : Measurable (regPhysical p s) := by
  have hZ : Measurable (fun y : RegEnv s.U => (Sum.elim y.2.1 y.1 : Noise s.U)) :=
    meas_sumElim (ζ := fun y : RegEnv s.U => y.2.1) (η := fun y : RegEnv s.U => y.1)
      (by fun_prop) (by fun_prop)
  have h := hB.comp (meas_amp (ζ := fun y : RegEnv s.U => (Sum.elim y.2.1 y.1 : Noise s.U))
    (Sum.elim (fun _ => (1 : ℝ)) (fun e => regPlain p s (Sum.inr e)) : Noise s.U) hZ)
  exact h

private theorem meas_tilt {C : Radius} (p : Parameters) (s : RegSite C)
    (hB : Measurable (boltzmann (X := Spin s.U))) : Measurable (regTilt p s) := by
  have hH : Measurable (fun x : RegInput s.U => fun τ : Spin s.U =>
      profileEnergy p (cavityProfile s.D.K s.i) x.1 τ + incident p s.D.K s.i x.2 τ) := by
    refine Measurable.of_eval fun τ => ?_
    exact (meas_amp_eval (amplitudes p (cavityProfile s.D.K s.i))
      (ζ := fun x : RegInput s.U => x.1) measurable_fst τ).add
      (meas_incident_eval p s.D.K s.i (g := fun x : RegInput s.U => x.2) measurable_snd τ)
  have h := hB.comp hH
  exact h

private theorem meas_regG {C : Radius} (s : RegSite C) (a : Noise s.U)
    (hB : Measurable (boltzmann (X := Spin s.U))) : Measurable (regG a) := by
  have h := hB.comp (meas_amp a (measurable_id (α := Noise s.U)))
  exact h

private theorem meas_oldMap {C : Radius} (p : Parameters) (s : RegSite C) :
    Measurable (regOldMap p s) := by
  unfold regOldMap
  refine Measurable.prodMk ?_ measurable_snd
  refine Measurable.of_eval fun j => ?_
  fun_prop

private theorem meas_newMap {C : Radius} (p : Parameters) (s : RegSite C) :
    Measurable (regNewMap p s) := by
  have hζ : Measurable (fun y : RegObs s.U × (s.U → ℝ) =>
      fun j : s.U => y.1.1 (Sum.inl j : Features s.U)) := by
    refine Measurable.of_eval fun j => ?_
    fun_prop
  have hW := meas_sumElim
    (ζ := fun y : RegObs s.U × (s.U → ℝ) => fun j : s.U => y.1.1 (Sum.inl j : Features s.U))
    (η := fun y : RegObs s.U × (s.U → ℝ) => y.2) hζ measurable_snd
  have hJ0 := (meas_regressed p.γ (regV p s)).snd.comp hW
  have hJ : Measurable (fun y : RegObs s.U × (s.U → ℝ) => regJ p s y.1.1 y.2) := hJ0
  unfold regNewMap
  exact Measurable.prodMk hJ (measurable_snd.comp measurable_fst)

public theorem RegKernelMaps : Parisi.RegKernelMapsStatement := by
  unfold RegKernelMapsStatement
  intro p C s hB
  exact ⟨meas_physical p s hB, meas_tilt p s hB, fun a => meas_regG s a hB,
    meas_oldMap p s, meas_newMap p s, meas_shifted p.γ (regV p s),
    meas_regressed p.γ (regV p s)⟩

end Parisi.Regression.Proofs
