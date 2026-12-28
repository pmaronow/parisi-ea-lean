module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

private lemma lcCap_one_eq {d : Dim} {L : Side} (b : Torus d L) :
    Parisi.lcCap 1 b = 1 / (2 * (d.val : ℝ)) := by
  simp only [Parisi.lcCap, one_ne_zero, ↓reduceIte, pow_one]
  ring

private lemma sum_zero_cap {d : Dim} {L : Side} (c : Torus d L → ℝ) (b : Torus d L) :
    (∑ t, |c t| * Parisi.lcCap 0 (b - t)) = |c b| := by
  rw [Finset.sum_eq_single b]
  · simp [Parisi.lcCap]
  · intro t _ ht
    have hne : b - t ≠ 0 := fun h => ht (sub_eq_zero.mp h).symm
    simp [Parisi.lcCap, hne]
  · intro h
    exact absurd (Finset.mem_univ b) h

public theorem LCCapFirst : Parisi.LCCapFirstStatement := by
  intro d L c b hb
  rw [sum_zero_cap, lcCap_one_eq]
  exact hb

end Parisi.LocalChain.Proofs

public theorem Parisi.LCCapFirst : Parisi.LCCapFirstStatement :=
  Parisi.LocalChain.Proofs.LCCapFirst
