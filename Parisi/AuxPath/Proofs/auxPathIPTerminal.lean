module
public import Parisi.AuxPath.Statements.IPMark

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial OAI.IsingPerceptron Parisi.AuxPath.IP

private lemma terminal_suffix {d : Dim} {L : Side} (H : Energy d L) (s : ℝ) (n : ℕ) :
    ∀ (i : ℕ) (x : Vec d L) (v : NoiseLeaf (Vec d L) n), i + n = depth d →
      noiseLeafTerminal n (fun j => continuation H s (i + j))
          (fun j => updateField d L s (i + j)) x v =
        backward H s 0 (fun a => x a + s * Real.sqrt (delta d) * ∑ j, noiseLeafMark n v j a) := by
  induction n with
  | zero =>
    intro i x v h
    have h0 : depth d - (i + 0) = 0 := by omega
    have hs : (fun a => x a + s * Real.sqrt (delta d) * ∑ j : Fin 0, noiseLeafMark 0 v j a) = x := by
      funext a
      simp
    simp only [noiseLeafTerminal, continuation, h0]
    rw [hs]
  | succ n ih =>
    intro i x v h
    have hlt : i < depth d := by omega
    have hu0 : updateField d L s (i + 0) (x, v.2.1) =
        fun a => x a + s * Real.sqrt (delta d) * v.2.1 a := by
      simp [updateField, hlt]
    have hX : (fun j => continuation H s (i + (j + 1))) =
        (fun j => continuation H s ((i + 1) + j)) := by
      funext j
      rw [show i + (j + 1) = (i + 1) + j by omega]
    have hU : (fun j => updateField d L s (i + (j + 1))) =
        (fun j => updateField d L s ((i + 1) + j)) := by
      funext j
      rw [show i + (j + 1) = (i + 1) + j by omega]
    have ih' := ih (i + 1) (fun a => x a + s * Real.sqrt (delta d) * v.2.1 a) v.2.2 (by omega)
    have hsum : ∀ a, ∑ j : Fin (n + 1), noiseLeafMark (n + 1) v j a
        = v.2.1 a + ∑ j : Fin n, noiseLeafMark n v.2.2 j a := by
      intro a
      rw [Fin.sum_univ_succ]
      simp [noiseLeafMark]
    simp only [noiseLeafTerminal]
    rw [hu0, hX, hU, ih']
    congr 1
    funext a
    simp only [hsum]
    ring

public theorem auxPathIPTerminal : Parisi.auxPathIPTerminalStatement := by
  unfold Parisi.auxPathIPTerminalStatement
  intro d L H s n i h x v
  exact terminal_suffix H s n i x v h

end Parisi.AuxPath.Proofs
