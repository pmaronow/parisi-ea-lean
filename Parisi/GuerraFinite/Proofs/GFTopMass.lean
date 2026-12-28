module
public import Parisi.GuerraFinite.Statements.Corrections

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory Set
open Parisi.Cascade

private lemma atom_le_last {r : ℕ} {q : Fin (r+1) → UnitQ} (hq : StrictMono q)
    (k : Fin (r+1)) : q k ≤ q (Fin.last r) :=
  hq.monotone (Fin.le_last k)

private lemma iic_last_ae_eq_univ {r : ℕ} (ν : OrderLaw) (q : Fin (r+1) → UnitQ)
    (h : AtomicGrid ν q) : Iic (q (Fin.last r)) =ᵐ[ν.toMeasure] univ := by
  obtain ⟨hq, -, hr⟩ := h
  have hmem : ∀ᵐ x ∂ν.toMeasure, x ∈ Iic (q (Fin.last r)) := by
    filter_upwards [hr] with x hx
    obtain ⟨k, rfl⟩ := hx
    exact Set.mem_Iic.mpr (atom_le_last hq k)
  filter_upwards [hmem] with x hx
  simp [hx]

public theorem GFTopMass : Parisi.GFTopMassStatement := by
  unfold Parisi.GFTopMassStatement
  intro ν r q h
  rw [measureReal_congr (iic_last_ae_eq_univ ν q h), probReal_univ]

end Parisi.GuerraFinite.Proofs
