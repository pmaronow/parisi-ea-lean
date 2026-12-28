module
public import Parisi.PinLikelihood.Statements.Pin

namespace Parisi.PinLikelihood.Proofs

open Parisi

private lemma lift_allTrue_sym2 {V : Type} (s : Sym2 V) :
    Sym2.lift ⟨fun i j => sign ((fun _ : V => true) i) * sign ((fun _ : V => true) j),
      fun _ _ => mul_comm _ _⟩ s = 1 := by
  induction s using Sym2.ind
  simp [sign]

private lemma edgeSign_allTrue {V : Type} (e : Edge V) :
    edgeSign (fun _ : V => true) e = 1 := by
  unfold edgeSign
  exact lift_allTrue_sym2 e.val

private lemma feature_allTrue {V : Type} (f : Features V) :
    feature (fun _ : V => true) f = 1 := by
  cases f with
  | inl y => simp [feature, sign]
  | inr e => exact edgeSign_allTrue e

private lemma energy_sub_allTrue {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (z : Noise V) (σ : Spin V) :
    profileEnergy p K z σ - profileEnergy p K z (fun _ => true) =
      ∑ f : Features V, amplitudes p K f * z f * (feature σ f - 1) := by
  unfold profileEnergy amplitudeEnergy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [feature_allTrue f]
  ring

public theorem plCenteredEnergy : Parisi.plCenteredEnergyStatement := by
  intro p d L z σ
  rw [energy_sub_allTrue, Fintype.sum_sum_type]
  congr 1

end Parisi.PinLikelihood.Proofs
