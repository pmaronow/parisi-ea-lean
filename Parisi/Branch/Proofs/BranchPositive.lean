module
public import Parisi.Branch.Statements.Flip

namespace Parisi.Branch.Proofs

private theorem dropSite_pad {V : Type} [DecidableEq V] {n : ℕ} (i : V)
    (u : Fin n → Parisi.Spin V) (j : ℕ) :
    Parisi.Branch.dropSite i (Parisi.Branch.pad u j) =
      Parisi.Branch.pad (fun t => Parisi.Branch.dropSite i (u t)) j := by
  simp only [Parisi.Branch.pad]
  split_ifs <;> rfl

private theorem test_eq {n : ℕ} (x : Parisi.Branch.Site n) (k : ℝ → ℝ) (z : x.Z)
    (u : Fin n → Parisi.Spin x.D.V) (hi : Parisi.Branch.pad u 0 x.i = true) :
    x.test k z (Parisi.Branch.pad u) =
      (↑(x.fullTest (Parisi.Branch.pad u) - x.center) : ℂ) *
        ((k (x.H z) : ℂ) * Parisi.Local.phase x.d.ω (x.localY z (Parisi.Branch.pad u 0))) := by
  simp [Parisi.Branch.Site.test, Parisi.Local.factorTerm, Parisi.Branch.wave,
    Parisi.Branch.Site.fullTest, Parisi.Branch.Site.center, Parisi.Branch.Site.localY,
    Parisi.Branch.Site.H, hi, Parisi.sign]

private theorem E_eq {n : ℕ} (x : Parisi.Branch.Site n)
    (hloc : ∀ (z : x.Z) (σ : Parisi.Spin x.D.V), x.localY z σ = x.Y (x.parts z).2.1 (Parisi.Branch.dropSite x.i σ))
    (hfull : ∀ σ : ℕ → Parisi.Spin x.D.V, x.fullTest σ = x.outsideTest (fun j => Parisi.Branch.dropSite x.i (σ j)))
    (z : x.Z) (u : Fin n → Parisi.Spin x.D.V) :
    x.E (x.parts z).2.1 (fun j => Parisi.Branch.dropSite x.i (u j)) =
      (↑(x.fullTest (Parisi.Branch.pad u) - x.center) : ℂ) * Parisi.Local.phase x.d.ω (x.localY z (Parisi.Branch.pad u 0)) := by
  have hv : Parisi.Branch.pad (fun t => Parisi.Branch.dropSite x.i (u t)) =
      fun j => Parisi.Branch.dropSite x.i (Parisi.Branch.pad u j) :=
    funext fun j => (dropSite_pad x.i u j).symm
  simp only [Parisi.Branch.Site.E, hv, ← hfull (Parisi.Branch.pad u), ← hloc z (Parisi.Branch.pad u 0)]

public theorem BranchPositive : Parisi.BranchPositiveStatement := by
  intro n x hx k z u
  obtain ⟨hloc, hfull⟩ := hx
  by_cases hi : Parisi.Branch.pad u 0 x.i = true
  · simp only [Parisi.Branch.Site.posPart, hi, ↓reduceIte]
    rw [test_eq x k z u hi, E_eq x hloc hfull z u]
    ring
  · simp [Parisi.Branch.Site.posPart, hi]

end Parisi.Branch.Proofs
