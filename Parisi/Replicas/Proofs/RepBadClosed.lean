module
public import Parisi.Replicas.Statements.Continuity

namespace Parisi.Replicas.Proofs

open Parisi

private theorem repBad_agree_closed {V : Type} (n : ℕ) :
    IsClosed {p : (ℕ → Spin V) × (ℕ → Spin V) | ∀ i < n, p.1 i = p.2 i} := by
  have key : {p : (ℕ → Spin V) × (ℕ → Spin V) | ∀ i < n, p.1 i = p.2 i} =
      ⋂ i, ⋂ (_ : i < n), {p : (ℕ → Spin V) × (ℕ → Spin V) | p.1 i = p.2 i} := by
    ext p
    simp
  rw [key]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)

private theorem repBad_sep_closed {V : Type} (h : C(ℕ → Spin V, ℝ)) (ε : ℝ) :
    IsClosed {p : (ℕ → Spin V) × (ℕ → Spin V) | ε ≤ |h p.1 - h p.2|} := by
  have hdiff : Continuous (fun p : (ℕ → Spin V) × (ℕ → Spin V) => |h p.1 - h p.2|) :=
    ((h.continuous.comp continuous_fst).sub (h.continuous.comp continuous_snd)).abs
  exact isClosed_le continuous_const hdiff

public theorem RepBadClosed : Parisi.RepBadClosedStatement := by
  intro V h ε n
  have hset : Parisi.repBadPairs h ε n =
      {p : (ℕ → Spin V) × (ℕ → Spin V) | ∀ i < n, p.1 i = p.2 i} ∩
        {p : (ℕ → Spin V) × (ℕ → Spin V) | ε ≤ |h p.1 - h p.2|} := by
    ext p
    simp [Parisi.repBadPairs]
  rw [hset]
  exact (repBad_agree_closed n).inter (repBad_sep_closed h ε)

end Parisi.Replicas.Proofs
