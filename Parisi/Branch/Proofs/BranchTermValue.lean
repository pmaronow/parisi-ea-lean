module
public import Parisi.Branch.Statements.Link

namespace Parisi.Branch.Proofs

private theorem pad_init_of_lt {V : Type} {n : ℕ} (u : Fin (n+1) → Parisi.Spin V)
    (j : ℕ) (hj : j < n) :
    Parisi.Branch.pad (Fin.init u) j = Parisi.Branch.pad u j := by
  unfold Parisi.Branch.pad
  simp only [hj, show j < n + 1 by omega, ↓reduceDIte]
  rfl

private theorem pad_last {V : Type} {n : ℕ} (u : Fin (n+1) → Parisi.Spin V) :
    Parisi.Branch.pad u n = u (Fin.last n) := by
  unfold Parisi.Branch.pad
  simp only [show n < n + 1 by omega, ↓reduceDIte]
  rfl

public theorem BranchTermValue : Parisi.BranchTermValueStatement := by
  intro n x hblock b g u hsum
  have h0 : 0 < n := by
    have := x.d.hn
    omega
  have hblock' : ∀ σ τ : ℕ → x.X, (∀ j, j < n → σ j = τ j) →
      x.outsideTest σ = x.outsideTest τ := hblock

  have hout : x.outsideTest (Parisi.Branch.pad (Fin.init u)) = x.outsideTest (Parisi.Branch.pad u) :=
    hblock' _ _ (fun j hj => pad_init_of_lt u j hj)

  have hY0 : x.Y g (Parisi.Branch.pad (Fin.init u) 0) = x.Y g (Parisi.Branch.pad u 0) :=
    congrArg (x.Y g) (pad_init_of_lt u 0 h0)
  have hE : x.E g (Fin.init u) = (↑(x.outsideTest (Parisi.Branch.pad u) - x.center) : ℂ) *
      Parisi.Local.phase x.d.ω (x.Y g (Parisi.Branch.pad u 0)) := by
    show (↑(x.outsideTest (Parisi.Branch.pad (Fin.init u)) - x.center) : ℂ) *
      Parisi.Local.phase x.d.ω (x.Y g (Parisi.Branch.pad (Fin.init u) 0)) = _
    rw [hout, hY0]
  have hlast : x.M g (Parisi.Branch.pad u n) = x.M g (u (Fin.last n)) := by
    rw [pad_last]

  have hS : Parisi.Branch.slope (x.M g) (x.M g (u (Fin.last n))) (Fin.init u) =
      (∑ j ∈ Finset.Ico 1 n, x.M g (Parisi.Branch.pad u j)) - (n : ℝ) * x.M g (Parisi.Branch.pad u n) := by
    unfold Parisi.Branch.slope
    rw [hsum, hlast]
  unfold Parisi.Branch.fresh
  rw [hE, hS]
  rfl

end Parisi.Branch.Proofs
