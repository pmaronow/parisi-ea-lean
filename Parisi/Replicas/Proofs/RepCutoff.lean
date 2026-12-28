module
public import Parisi.Replicas.Statements.Continuity

namespace Parisi.Replicas.Proofs

open Filter Topology

private theorem mem_repBadPairs_iff {V : Type} (h : C(ℕ → Parisi.Spin V, ℝ)) (ε : ℝ) (n : ℕ)
    (p : (ℕ → Parisi.Spin V) × (ℕ → Parisi.Spin V)) :
    p ∈ Parisi.repBadPairs h ε n ↔ (∀ i < n, p.1 i = p.2 i) ∧ ε ≤ |h p.1 - h p.2| :=
  Iff.rfl

private theorem repBadPairs_succ_subset {V : Type} (h : C(ℕ → Parisi.Spin V, ℝ)) (ε : ℝ) (n : ℕ) :
    Parisi.repBadPairs h ε (n + 1) ⊆ Parisi.repBadPairs h ε n := by
  intro p hp
  rw [mem_repBadPairs_iff] at hp ⊢
  exact ⟨fun i hi => hp.1 i (Nat.lt_succ_of_lt hi), hp.2⟩

private theorem repBadPairs_iInter_false {V : Type} (h : C(ℕ → Parisi.Spin V, ℝ)) (ε : ℝ)
    (hε : 0 < ε) (p : (ℕ → Parisi.Spin V) × (ℕ → Parisi.Spin V))
    (hp : p ∈ ⋂ n, Parisi.repBadPairs h ε n) : False := by
  have hagree : p.1 = p.2 := by
    funext i
    have hi := (mem_repBadPairs_iff h ε (i + 1) p).1 (Set.mem_iInter.1 hp (i + 1))
    exact hi.1 i (Nat.lt_succ_self i)
  have h0 := (mem_repBadPairs_iff h ε 0 p).1 (Set.mem_iInter.1 hp 0)
  rw [hagree, sub_self, abs_zero] at h0
  linarith [h0.2]

public theorem RepCutoff : Parisi.RepCutoffStatement := by
  intro V h ε hε hclosed
  by_contra hno

  have hbad : ∀ n : ℕ, (Parisi.repBadPairs h ε n).Nonempty := by
    intro n
    by_contra hn
    apply hno
    refine ⟨n, fun x y hxy => ?_⟩
    by_contra hlt
    exact hn ⟨(x, y), (mem_repBadPairs_iff h ε n (x, y)).2 ⟨hxy, not_lt.1 hlt⟩⟩
  have hcpt : IsCompact (Parisi.repBadPairs h ε 0) := (hclosed 0).isCompact
  obtain ⟨p, hp⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (Parisi.repBadPairs h ε) (repBadPairs_succ_subset h ε) hbad hcpt hclosed
  exact repBadPairs_iInter_false h ε hε p hp

end Parisi.Replicas.Proofs
