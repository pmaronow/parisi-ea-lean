module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open Parisi Parisi.Local

private lemma pin_inl (p : Parameters) {V : Type} [DecidableEq V] (K : Profile V) (i : V)
    (h : ℝ) (z : Noise V) (σ : Spin V) :
    amplitudes p K (Sum.inl i) * sensPin p i h z (Sum.inl i) * feature σ (Sum.inl i)
      = h * sign (σ i) := by
  have hγ : Real.sqrt p.γ ≠ 0 := (Real.sqrt_pos.mpr p.hγ).ne'
  simp only [amplitudes, sensPin, feature, Function.update_self, Sum.elim_inl]
  field_simp

private lemma edge_entry_cav {V : Type} {i : V} (K : Profile V) (e : Edge (Outside i)) :
    edgeEntry K ⟨e.val.map Subtype.val,
        fun h => e.property ((Sym2.isDiag_map Subtype.val_injective).mp h)⟩
      = edgeEntry (cavityProfile K i) e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b => simp [edgeEntry, cavityProfile]

private lemma edge_sign_cav {V : Type} {i : V} (σ : Spin V) (e : Edge (Outside i)) :
    edgeSign σ ⟨e.val.map Subtype.val,
        fun h => e.property ((Sym2.isDiag_map Subtype.val_injective).mp h)⟩
      = edgeSign (fun j : Outside i => σ j.val) e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b => simp [edgeSign]

private lemma col_vertex {V : Type} [DecidableEq V] (p : Parameters) (K : Profile V) (i : V)
    (h : ℝ) (z : Noise V) (σ : Spin V) (x : Outside i) :
    amplitudes p K (sensColumns i (.inl (.inl x))) * sensPin p i h z (sensColumns i (.inl (.inl x)))
        * feature σ (sensColumns i (.inl (.inl x))) =
      amplitudes p (cavityProfile K i) (.inl x) * (sensProject i z).1 (.inl x)
        * feature (fun j : Outside i => σ j.val) (.inl x) := by
  have hne : sensColumns i (.inl (.inl x)) ≠ Sum.inl i := by
    simpa [sensColumns] using x.property
  rw [sensPin, Function.update_of_ne hne]
  simp only [sensColumns, sensProject, amplitudes, feature, Sum.elim_inl]

private lemma col_edge {V : Type} [DecidableEq V] (p : Parameters) (K : Profile V) (i : V)
    (h : ℝ) (z : Noise V) (σ : Spin V) (e : Edge (Outside i)) :
    amplitudes p K (sensColumns i (.inl (.inr e))) * sensPin p i h z (sensColumns i (.inl (.inr e)))
        * feature σ (sensColumns i (.inl (.inr e))) =
      amplitudes p (cavityProfile K i) (.inr e) * (sensProject i z).1 (.inr e)
        * feature (fun j : Outside i => σ j.val) (.inr e) := by
  have hne : sensColumns i (.inl (.inr e)) ≠ Sum.inl i := by
    simp [sensColumns]
  rw [sensPin, Function.update_of_ne hne]
  simp only [sensColumns, sensProject, amplitudes, feature, Sum.elim_inr]
  rw [edge_entry_cav K e, edge_sign_cav σ e]

private lemma col_bond {V : Type} [DecidableEq V] (p : Parameters) (K : Profile V)
    (hK : ValidProfile K) (i : V) (h : ℝ) (z : Noise V) (σ : Spin V) (x : Outside i) :
    amplitudes p K (sensColumns i (.inr x)) * sensPin p i h z (sensColumns i (.inr x))
        * feature σ (sensColumns i (.inr x)) =
      sign (σ i) * (Real.sqrt (p.t * K i x.val) * (sensProject i z).2 x * sign (σ x.val)) := by
  have hne : sensColumns i (.inr x) ≠ Sum.inl i := by
    simp [sensColumns]
  have hE : edgeEntry K ⟨s(i, x.val), fun h => x.property (Sym2.mk_isDiag_iff.mp h).symm⟩
      = K i x.val := by
    simp only [edgeEntry, Sym2.lift_mk]
    rw [hK.1 x.val i]
    ring
  rw [sensPin, Function.update_of_ne hne]
  simp only [sensColumns, sensProject, amplitudes, feature, edgeSign, Sum.elim_inr, Sym2.lift_mk]
  rw [hE]
  ring

private lemma sum_cavity {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (i : V) (h : ℝ) (z : Noise V) (σ : Spin V) :
    (∑ j : Features (Outside i), amplitudes p K (sensColumns i (.inl j))
        * sensPin p i h z (sensColumns i (.inl j)) * feature σ (sensColumns i (.inl j))) =
      ∑ e : Features (Outside i), amplitudes p (cavityProfile K i) e * (sensProject i z).1 e
        * feature (fun j : Outside i => σ j.val) e := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases j with x | e
  · exact col_vertex p K i h z σ x
  · exact col_edge p K i h z σ e

private lemma sum_incident {V : Type} [Fintype V] [DecidableEq V] (p : Parameters)
    (K : Profile V) (hK : ValidProfile K) (i : V) (h : ℝ) (z : Noise V) (σ : Spin V) :
    (∑ j : Outside i, amplitudes p K (sensColumns i (.inr j))
        * sensPin p i h z (sensColumns i (.inr j)) * feature σ (sensColumns i (.inr j))) =
      sign (σ i) * Parisi.Local.incident p K i (sensProject i z).2 (fun j => σ j.val) := by
  unfold Parisi.Local.incident
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => col_bond p K hK i h z σ j

public theorem SensPinEnergyStep : Parisi.SensPinEnergyStepStatement := by
  unfold Parisi.SensPinEnergyStepStatement Parisi.SensPinEnergyStatement
  intro hsum p V _ _ K hK i h z σ
  dsimp only
  have hs : (∑ e : Features V, amplitudes p K e * sensPin p i h z e * feature σ e) =
      amplitudes p K (Sum.inl i) * sensPin p i h z (Sum.inl i) * feature σ (Sum.inl i)
        + (∑ j : Features (Outside i), amplitudes p K (sensColumns i (.inl j))
            * sensPin p i h z (sensColumns i (.inl j)) * feature σ (sensColumns i (.inl j)))
        + (∑ j : Outside i, amplitudes p K (sensColumns i (.inr j))
            * sensPin p i h z (sensColumns i (.inr j)) * feature σ (sensColumns i (.inr j))) :=
    hsum V i (fun e => amplitudes p K e * sensPin p i h z e * feature σ e)
  unfold profileEnergy amplitudeEnergy
  rw [hs, pin_inl, sum_cavity, sum_incident p K hK i h z σ]
  ring

end Parisi.Sensitivity.Proofs
