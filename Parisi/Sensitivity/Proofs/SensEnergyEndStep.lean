module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

open Parisi Parisi.Local

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma sensEnd_sum_terms (p : Parameters) (K : Profile V) :
    ∑ i : V, ∑ j : V, p.t * K i j * (1 - pairQ p K i j) =
      p.t * (∑ i : V, row K i) - p.t * ∑ i : V, ∑ j : V, K i j * pairQ p K i j := by
  have h1 : ∀ i j : V, p.t * K i j * (1 - pairQ p K i j) =
      p.t * K i j - p.t * (K i j * pairQ p K i j) := fun i j => by ring
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, row]

private lemma sensEnd_cancel (c t S T E : ℝ)
    (hE : 2 * E = t * S - t * T) (hSc : c * (S / c) = S) (hTc : c * (T / c) = T) :
    E = 2 * c * (t / 4 * (S / c - T / c)) := by
  linear_combination (1 / 2 : ℝ) * hE - (t / 2) * hSc + (t / 2) * hTc

public theorem SensEnergyEndStep : Parisi.SensEnergyEndStepStatement := by
  intro hSum hProfile p V instF instD instN C K hK hrow
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos).ne'
  have hE := hSum p V K hK
  rw [sensEnd_sum_terms] at hE
  have hF := (hProfile p V K C hK hrow).2.1
  unfold Parisi.Local.correction
  rw [hF]
  simp only [Parisi.mean, row]
  exact sensEnd_cancel _ _ _ _ _ hE (by field_simp) (by field_simp)

end Parisi.Sensitivity.Proofs
