module
public import Parisi.Concavity.Statements.Model
public import Parisi.Vendor.Spin.SpinGlassOrder.ReplicaSignChange

namespace Parisi.Concavity.Proofs

private theorem edgeSign_eq_monomial {V : Type} [DecidableEq V]
    (hf : CcFeaturesStatement) (σ : Spin V) (e : Edge V) :
    edgeSign σ e = SpinGlass.spinMonomial (ccSites V) (Sum.inr e) σ :=
  (hf V σ (Sum.inr e)).symm

private theorem edgeSign_spinProduct {V : Type} [Fintype V] [DecidableEq V]
    (hf : CcFeaturesStatement) (σ τ : Spin V) (e : Edge V) :
    edgeSign (Local.spinProduct σ τ) e = edgeSign σ e * edgeSign τ e := by
  rw [edgeSign_eq_monomial hf, edgeSign_eq_monomial hf, edgeSign_eq_monomial hf]
  exact SpinGlass.spinMonomial_spinProduct (ccSites V) (Sum.inr e) σ τ

private theorem sq_sum_mul_eq_pair {ι : Type} [Fintype ι] (p x : ι → ℝ) (y : ι → ι → ℝ)
    (hxy : ∀ σ τ, x σ * x τ = y σ τ) :
    (∑ σ, p σ * x σ) ^ 2 = ∑ σ, ∑ τ, p σ * p τ * y σ τ := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← hxy]
  ring

public theorem CcReplicaSquare : Parisi.CcReplicaSquareStatement := by
  intro hf hw V _ _ h s e z
  dsimp only
  have hmean : SpinGlass.meanSpinMonomial (ccSites V) (Sum.elim h s) z (Sum.inr e) =
      ∑ σ, Local.spinWeight (Local.varianceAmplitude h s) z σ * edgeSign σ e := by
    unfold SpinGlass.meanSpinMonomial
    apply Finset.sum_congr
    · exact congrArg (@Finset.univ (Spin V)) (Subsingleton.elim _ _)
    · intro σ _
      rw [hw V h s z σ, edgeSign_eq_monomial hf σ e]
  have key : (∑ σ, Local.spinWeight (Local.varianceAmplitude h s) z σ * edgeSign σ e) ^ 2 =
      ∑ σ, ∑ τ, Local.spinWeight (Local.varianceAmplitude h s) z σ *
        Local.spinWeight (Local.varianceAmplitude h s) z τ * edgeSign (Local.spinProduct σ τ) e :=
    sq_sum_mul_eq_pair (fun σ => Local.spinWeight (Local.varianceAmplitude h s) z σ)
      (fun σ => edgeSign σ e) (fun σ τ => edgeSign (Local.spinProduct σ τ) e)
      (fun σ τ => (edgeSign_spinProduct hf σ τ e).symm)
  exact ⟨key, key.symm.trans (congrArg (fun x : ℝ => x ^ 2) hmean.symm)⟩

end Parisi.Concavity.Proofs
