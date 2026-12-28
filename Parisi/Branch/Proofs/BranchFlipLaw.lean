module
public import Parisi.Branch.Statements.Flip

namespace Parisi.Branch.Proofs

private lemma decide_decide_eq (a b : Bool) : decide (a = decide (a = b)) = b := by
  cases a <;> cases b <;> rfl

private lemma sign_decide_eq (a b : Bool) :
    Parisi.sign (decide (a = b)) = Parisi.sign a * Parisi.sign b := by
  cases a <;> cases b <;> simp [Parisi.sign]

private lemma spinProduct_spinProduct {V : Type} (f σ : Parisi.Spin V) :
    Parisi.Local.spinProduct f (Parisi.Local.spinProduct f σ) = σ := by
  funext i
  exact decide_decide_eq (f i) (σ i)

private lemma edgeSign_spinProduct {V : Type} (σ τ : Parisi.Spin V) (e : Parisi.Edge V) :
    Parisi.edgeSign (Parisi.Local.spinProduct σ τ) e =
      Parisi.edgeSign σ e * Parisi.edgeSign τ e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    simp only [Parisi.edgeSign, Parisi.Local.spinProduct, Sym2.lift_mk]
    rw [sign_decide_eq, sign_decide_eq]
    ring

private lemma feature_spinProduct {V : Type} (σ τ : Parisi.Spin V) (e : Parisi.Features V) :
    Parisi.feature (Parisi.Local.spinProduct σ τ) e =
      Parisi.feature σ e * Parisi.feature τ e := by
  rcases e with v | e
  · exact sign_decide_eq (σ v) (τ v)
  · exact edgeSign_spinProduct σ τ e

private lemma changeSpin_changeSpin {n : ℕ} (x : Parisi.Branch.Site n) (τ : Parisi.Spin x.D.V) :
    x.changeSpin (x.changeSpin τ) = τ :=
  spinProduct_spinProduct x.flip τ

private lemma changeSpin_bijective {n : ℕ} (x : Parisi.Branch.Site n) :
    Function.Bijective x.changeSpin := by
  have hinv : Function.Involutive x.changeSpin := by
    intro τ
    exact changeSpin_changeSpin x τ
  exact hinv.bijective

private lemma changeTuple_bijective {n : ℕ} (x : Parisi.Branch.Site n) :
    Function.Bijective x.changeTuple := by
  have hinv : Function.Involutive x.changeTuple := by
    intro u
    funext j
    exact changeSpin_changeSpin x (u j)
  exact hinv.bijective

private lemma energy_turn {n : ℕ} (x : Parisi.Branch.Site n) (z : x.Z)
    (τ : Parisi.Spin x.D.V) :
    x.energy (x.turn z) τ = x.energy z (x.changeSpin τ) := by
  simp only [Parisi.Branch.Site.energy, Parisi.Branch.Site.turn, Parisi.Branch.Site.changeSpin,
    Parisi.Local.gaugeNoise, Parisi.profileEnergy, Parisi.amplitudeEnergy]
  apply Finset.sum_congr rfl
  intro e _
  simp only [feature_spinProduct]
  ring

private lemma measurable_turn {n : ℕ} (x : Parisi.Branch.Site n) : Measurable x.turn := by
  unfold Parisi.Branch.Site.turn Parisi.Local.gaugeNoise
  exact Measurable.of_eval fun j => by fun_prop

private lemma turn_measurePreserving {n : ℕ} (x : Parisi.Branch.Site n)
    (hG : Parisi.Contracts.GaugeStatement) :
    MeasureTheory.MeasurePreserving x.turn x.μZ x.μZ :=
  ⟨measurable_turn x,
    congrArg MeasureTheory.ProbabilityMeasure.toMeasure ((hG x.D.V (fun _ => 0)).1 x.flip)⟩

private lemma partition_turn {n : ℕ} (x : Parisi.Branch.Site n) (z : x.Z) :
    Parisi.partition (x.energy (x.turn z)) = Parisi.partition (x.energy z) := by
  unfold Parisi.partition
  refine Fintype.sum_bijective x.changeSpin (changeSpin_bijective x) _ _ ?_
  intro σ
  exact congrArg Real.exp (energy_turn x z σ)

private lemma bw_turn {n : ℕ} (x : Parisi.Branch.Site n) (z : x.Z) (τ : Parisi.Spin x.D.V) :
    Parisi.Branch.bw (x.energy (x.turn z)) (x.changeSpin τ) =
      Parisi.Branch.bw (x.energy z) τ := by
  unfold Parisi.Branch.bw
  rw [partition_turn x z, energy_turn, changeSpin_changeSpin]

private lemma weight_turn {n : ℕ} (x : Parisi.Branch.Site n) (z : x.Z)
    (u : Fin n → Parisi.Spin x.D.V) :
    Parisi.Branch.mass (Parisi.Branch.bw (x.energy (x.turn z))) (x.changeTuple u) =
      Parisi.Branch.mass (Parisi.Branch.bw (x.energy z)) u := by
  unfold Parisi.Branch.mass
  exact Finset.prod_congr rfl fun j _ => bw_turn x z (u j)

public theorem BranchFlipLaw : Parisi.BranchFlipLawStatement := by
  unfold Parisi.BranchFlipLawStatement
  intro hG n x
  unfold Parisi.Branch.Site.flipLaw
  exact ⟨changeTuple_bijective x, turn_measurePreserving x hG, fun z u => weight_turn x z u⟩

end Parisi.Branch.Proofs
