module
public import Parisi.TorusProfile.Statements.Energy

namespace Parisi.TorusProfile.Proofs

open Parisi

private lemma amplitude_at_edge {V : Type} (p : Parameters) (K : Profile V) (e : Edge V)
    (c : ℝ) (h : edgeEntry K e = c) :
    amplitudes p K (.inr e) = Real.sqrt (p.t * c) := by
  show Real.sqrt (p.t * edgeEntry K e) = _
  rw [h]

private lemma sqrt_entry_eq_coupling (p : Parameters) (d : Dim) :
    Real.sqrt (p.t * (2 * (d.val : ℝ))⁻¹) = coupling p d := by
  unfold coupling
  rw [div_eq_mul_inv]

private lemma edgeSign_of_mk {V : Type} (σ : Spin V) (e : Edge V) (x y : V)
    (h : e.val = Sym2.mk x y) :
    edgeSign σ e = sign (σ x) * sign (σ y) := by
  unfold edgeSign
  rw [h, Sym2.lift_mk]

private lemma feature_inr {V : Type} (σ : Spin V) (e : Edge V) :
    feature σ (.inr e) = edgeSign σ e := rfl

public theorem tpStepTerm : Parisi.tpStepTermStatement := by
  unfold Parisi.tpStepTermStatement
  intro p d L b hb q hq z σ
  unfold Parisi.tpStepTerm Parisi.tpEdgeTerm
  have hA : amplitudes p (torusK d L) (.inr (b q)) = coupling p d := by
    rw [amplitude_at_edge p (torusK d L) (b q) _ hq, sqrt_entry_eq_coupling]
  have hF : feature σ (.inr (b q)) = sign (σ q.1) * sign (σ (q.1 + axis q.2)) := by
    rw [feature_inr]
    exact edgeSign_of_mk σ (b q) _ _ (hb q)
  rw [hA, hF]
  ring

end Parisi.TorusProfile.Proofs
