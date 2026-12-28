module
public import Parisi.NeighborPair.Statements.Transport

namespace Parisi.NeighborPair.Proofs

private theorem abs_sign_one (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private theorem abs_u_one {V : Type} (σ : ℕ → Parisi.Spin V) (i j : ℕ) (x : V) :
    |Parisi.u σ i j x| = 1 := by
  unfold Parisi.u
  rw [abs_mul, abs_sign_one, abs_sign_one, mul_one]

private theorem labels_lt_four (c : Parisi.Main.Pattern) :
    c.labels.1 < 4 ∧ c.labels.2 < 4 := by
  cases c <;> simp [Parisi.Main.Pattern.labels]

private theorem u_congr_four {V : Type} {σ τ : ℕ → Parisi.Spin V}
    (h : ∀ k < 4, σ k = τ k) {i j : ℕ} (hi : i < 4) (hj : j < 4) (x : V) :
    Parisi.u σ i j x = Parisi.u τ i j x := by
  unfold Parisi.u
  rw [h i hi, h j hj]

private theorem npPairTest_first {d : Parisi.Dim} {L : Parisi.Side}
    (x z : Parisi.Torus d L) (c : Parisi.Main.Pattern) :
    Parisi.Spatial.First 4 (Parisi.npPairTest x z c) := by
  intro σ τ h
  have hl := labels_lt_four c
  show Parisi.u σ 0 1 x * Parisi.u σ c.labels.1 c.labels.2 z =
    Parisi.u τ 0 1 x * Parisi.u τ c.labels.1 c.labels.2 z
  rw [u_congr_four h (by norm_num) (by norm_num) x,
    u_congr_four h hl.1 hl.2 z]

private theorem npPairTest_unit {d : Parisi.Dim} {L : Parisi.Side}
    (x z : Parisi.Torus d L) (c : Parisi.Main.Pattern) :
    Parisi.Spatial.UnitTest (Parisi.npPairTest x z c) := by
  intro σ
  show |Parisi.u σ 0 1 x * Parisi.u σ c.labels.1 c.labels.2 z| ≤ 1
  have h1 := abs_u_one σ 0 1 x
  have h2 := abs_u_one σ c.labels.1 c.labels.2 z
  simp [abs_mul, h1, h2]

public theorem npPairEligible : Parisi.npPairEligibleStatement := by
  intro d L x z c
  exact ⟨npPairTest_first x z c, npPairTest_unit x z c⟩

end Parisi.NeighborPair.Proofs
