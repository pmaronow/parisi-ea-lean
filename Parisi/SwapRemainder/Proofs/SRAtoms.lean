module
public import Parisi.SwapRemainder.Statements.Signed

namespace Parisi.SwapRemainder.Proofs

open Parisi

private theorem sRAtom_fill_eq (hf : SRFiberStatement) {d : Dim} {L : Side} {n : ℕ}
    (z : SRTuple d L n) : ∀ w : SRTuple d L n, sRAtom z (sRFill w) = if w = z then 1 else 0 :=
  (hf d L n z).2.2.2

private theorem sRAtom_first (hf : SRFiberStatement) {d : Dim} {L : Side} {n : ℕ}
    (z : SRTuple d L n) : Spatial.First n (sRAtom z) :=
  (hf d L n z).2.1

private theorem sRMass_eq_of_rule (hf : SRFiberStatement) {d : Dim} {L : Side} {n : ℕ}
    (E : Spatial.Test d L → ℝ) (q : SRTuple d L n → ℝ)
    (hq : ∀ U : Spatial.Test d L, Spatial.First n U → E U = ∑ z, q z * U (sRFill z))
    (z : SRTuple d L n) : sRMass n E z = q z := by
  unfold sRMass
  rw [hq (sRAtom z) (sRAtom_first hf z)]
  simp only [sRAtom_fill_eq hf z]
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hw
    simp [hw]
  · intro h
    exact absurd (Finset.mem_univ z) h

public theorem SRAtoms : Parisi.SRAtomsStatement := by
  unfold Parisi.SRAtomsStatement
  intro hf d L n E hE
  obtain ⟨q, hq0, _hsum, hq⟩ := hE n
  have hmass : ∀ z : SRTuple d L n, sRMass n E z = q z :=
    fun z => sRMass_eq_of_rule hf E q hq z
  constructor
  · intro z
    rw [hmass z]
    exact hq0 z
  · unfold sREval
    intro U hU
    simp only [hmass]
    exact hq U hU

end Parisi.SwapRemainder.Proofs
