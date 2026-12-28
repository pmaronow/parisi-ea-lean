module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial Parisi.Local

private lemma sign_bool_mul_decide (a b : Bool) :
    sign a * sign (decide (a = b)) = sign b := by
  cases a <;> cases b <;> simp [sign]

private lemma spinProduct_apply_eq_decide {V : Type} (σ τ : Spin V) (i : V) :
    spinProduct σ τ i = decide (σ i = τ i) := rfl

private lemma sign_mul_sign_spinProduct {V : Type} (σ τ : Spin V) (i : V) :
    sign (σ i) * sign (spinProduct σ τ i) = sign (τ i) :=
  sign_bool_mul_decide (σ i) (τ i)

private lemma bool_decide_involutive (a b : Bool) :
    decide (a = decide (a = b)) = b := by
  cases a <;> cases b <;> rfl

private lemma spinProduct_spinProduct {V : Type} (σ τ : Spin V) :
    spinProduct σ (spinProduct σ τ) = τ :=
  funext fun i => bool_decide_involutive (σ i) (τ i)

private lemma spinProduct_self {V : Type} (σ : Spin V) :
    spinProduct σ σ = allPlus V :=
  funext fun i => by simp [spinProduct, allPlus]

private def gaugePerm {V : Type} (σ : Spin V) : Equiv.Perm (Spin V) :=
  Function.Involutive.toPerm (spinProduct σ) (fun τ => spinProduct_spinProduct σ τ)

private lemma gaugePerm_apply {V : Type} (σ τ : Spin V) :
    gaugePerm σ τ = spinProduct σ τ := rfl

private lemma edgeSign_mul_spinProduct {V : Type} (σ τ : Spin V) (e : Edge V) :
    edgeSign σ e * edgeSign (spinProduct σ τ) e = edgeSign τ e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | hf i j =>
    simp only [edgeSign, Sym2.lift_mk]
    rw [mul_mul_mul_comm, sign_mul_sign_spinProduct σ τ i, sign_mul_sign_spinProduct σ τ j]

private lemma feature_mul_spinProduct {V : Type} (σ τ : Spin V) (e : Features V) :
    feature σ e * feature (spinProduct σ τ) e = feature τ e := by
  cases e with
  | inl i => exact sign_mul_sign_spinProduct σ τ i
  | inr f => exact edgeSign_mul_spinProduct σ τ f

private lemma profileEnergy_gauge {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (σ τ : Spin V) (z : Noise V) :
    profileEnergy p K (gaugeNoise σ z) (spinProduct σ τ) = profileEnergy p K z τ := by
  unfold profileEnergy amplitudeEnergy gaugeNoise
  refine Finset.sum_congr rfl fun e _ => ?_
  linear_combination (amplitudes p K e * z e) * feature_mul_spinProduct σ τ e

public theorem auxPathProjGaugeAction : Parisi.auxPathProjGaugeActionStatement := by
  unfold Parisi.auxPathProjGaugeActionStatement Parisi.auxPathProjAction
  intro d L σ hpres
  refine ⟨gaugePerm σ, ?_, hpres, ?_, ?_, ?_, ?_⟩
  · rw [gaugePerm_apply, spinProduct_self]
  · intro x y c
    funext v
    simp only [signedVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro x τ
    rw [gaugePerm_apply]
    simp only [twist, signedVec]
    refine Finset.sum_congr rfl fun v _ => ?_
    linear_combination (x v) * sign_mul_sign_spinProduct σ τ v
  · intro p z τ
    rw [gaugePerm_apply]
    exact profileEnergy_gauge p (torusK d L) σ τ (noisePart z)
  · intro z k
    funext y
    unfold pathAt
    simp only [auxPathProjGauge, pathPart, signedVec, Sum.elim_inr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

end Parisi.AuxPath.Proofs
