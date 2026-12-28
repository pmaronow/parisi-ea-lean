module
public import Parisi.RetentionIdentity.Statements.Sampling

namespace Parisi.RetentionIdentity.Proofs

private theorem riBit_erase_of_ne {V : Type} [DecidableEq V] (s : Finset V) {i j : V}
    (h : i ≠ j) : Parisi.riBit (s.erase j) i = Parisi.riBit s i := by
  unfold Parisi.riBit
  by_cases hi : i ∈ s
  · simp [Finset.mem_erase, h, hi]
  · simp [Finset.mem_erase, hi]

private theorem riMark_mul_bit_eq {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (i j : V) :
    ∑ s : Finset V, Parisi.riMark a i s * Parisi.riBit s j =
      ∑ s : Finset V, Parisi.Local.bernoulliMass a s * Parisi.riBit s j * (Parisi.riBit s i / a) := by
  apply Finset.sum_congr rfl
  intro s _
  unfold Parisi.riMark
  ring

private theorem bit_div_eq_riMark {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (i : V) :
    ∑ s : Finset V, Parisi.Local.bernoulliMass a s * (Parisi.riBit s i / a) =
      ∑ s : Finset V, Parisi.riMark a i s := by
  apply Finset.sum_congr rfl
  intro s _
  unfold Parisi.riMark
  ring

public theorem riMarkFirstStep : Parisi.riMarkFirstStepStatement := by
  unfold Parisi.riMarkFirstStepStatement
  intro hInd hOne V _ _ a ha i j hji
  have h1 : ∑ s : Finset V, Parisi.Local.bernoulliMass a s * Parisi.riBit s j * (Parisi.riBit s i / a) =
      a * ∑ s : Finset V, Parisi.Local.bernoulliMass a s * (Parisi.riBit s i / a) :=
    hInd V a j (fun s => Parisi.riBit s i / a)
      (fun s _ => by
        show Parisi.riBit (s.erase j) i / a = Parisi.riBit s i / a
        rw [riBit_erase_of_ne s (Ne.symm hji)])
  calc ∑ s : Finset V, Parisi.riMark a i s * Parisi.riBit s j
      = ∑ s : Finset V, Parisi.Local.bernoulliMass a s * Parisi.riBit s j * (Parisi.riBit s i / a) :=
        riMark_mul_bit_eq a i j
    _ = a * ∑ s : Finset V, Parisi.Local.bernoulliMass a s * (Parisi.riBit s i / a) := h1
    _ = a * ∑ s : Finset V, Parisi.riMark a i s := by
        rw [bit_div_eq_riMark a i]
    _ = a := by
        rw [hOne V a ha i, mul_one]

end Parisi.RetentionIdentity.Proofs
