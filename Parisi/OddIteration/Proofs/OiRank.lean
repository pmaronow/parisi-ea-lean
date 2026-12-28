module
public import Parisi.OddIteration.Statements.Control

namespace Parisi.OddIteration.Proofs

private theorem oi_rank_split (m h j : ℕ) (hh : h < 2*m) :
    oiRank m h j = (2*m-(h+1))*(4*m+1) + (4*m+1) + (4*m-j) := by
  have e : 2*m-h = (2*m-(h+1)) + 1 := by omega
  have e2 : (2*m-h)*(4*m+1) = (2*m-(h+1))*(4*m+1) + (4*m+1) := by
    rw [e, Nat.add_mul, Nat.one_mul]
  unfold oiRank
  omega

private theorem oi_rank_grow (m h j : ℕ) (hj : j < 4*m) :
    oiRank m h (j+1) + 1 = oiRank m h j := by
  unfold oiRank
  omega

private theorem oi_rank_shrink (m h j l : ℕ) (hh : h < 2*m) (hl : l < j) (hj : j ≤ 4*m) :
    oiRank m (h+1) l + (4*m+1) = oiRank m h j + (j - l) := by
  have e : 2*m-h = (2*m-(h+1)) + 1 := by omega
  have e2 : (2*m-h)*(4*m+1) = (2*m-(h+1))*(4*m+1) + (4*m+1) := by
    rw [e, Nat.add_mul, Nat.one_mul]
  unfold oiRank
  omega

private theorem oi_rank_init (m k : ℕ) (hm : 4 ≤ m) (hk : k ≤ 4*m) :
    0 + oiRank m 0 k ≤ 10*m^2 := by
  have e : oiRank m 0 k = 2*m*(4*m+1) + (4*m-k) := by
    unfold oiRank
    rw [Nat.sub_zero]
  have e2 : 2*m*(4*m+1) = 8*m^2 + 2*m := by ring
  have h6 : 6*m ≤ 2*m^2 := by nlinarith
  omega

public theorem OiRank : Parisi.oiRankStatement := by
  unfold Parisi.oiRankStatement
  intro m k hm hk
  refine ⟨?_, ?_⟩
  · unfold oiState
    refine ⟨by omega, by omega, oi_rank_init m k hm hk, ?_⟩
    intro _ h0
    omega
  · intro t h j hs hh hj
    unfold oiState at hs
    obtain ⟨hh2, hj2, hr, -⟩ := hs
    have hpos : 4*m+1 ≤ oiRank m h j := by
      have e := oi_rank_split m h j hh
      omega
    refine ⟨by omega, ?_⟩
    intro l hl
    rcases hl with hl | hl
    ·
      subst hl
      have hg := oi_rank_grow m h j hj
      have hn : ¬ (j+1 < j) := by omega
      have hinc : oiInc h j (j+1) = h := by
        unfold oiInc
        simp [hn]
      rw [hinc]
      refine ⟨by omega, ?_⟩
      unfold oiState
      refine ⟨hh2, by omega, by omega, ?_⟩
      intro _ h0
      omega
    ·
      have hs := oi_rank_shrink m h j l hh hl hj2
      have hp : l < j := hl
      have hinc : oiInc h j l = h+1 := by
        unfold oiInc
        simp [hp]
      rw [hinc]
      refine ⟨by omega, ?_⟩
      unfold oiState
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro _ h0
      omega

end Parisi.OddIteration.Proofs
