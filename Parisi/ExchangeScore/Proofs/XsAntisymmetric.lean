module
public import Parisi.ExchangeScore.Statements.Trace

namespace Parisi.ExchangeScore.Proofs

open Parisi Parisi.Spatial

private lemma xsLast_apply_of_lt {d : Dim} {L : Side} (n : ℕ) (σ : Config d L) {a : ℕ}
    (ha : a < n) : xsLast n σ a = σ a := by
  have h1 : a ≠ n := by omega
  have h2 : a ≠ n + 1 := by omega
  show σ (Equiv.swap n (n+1) a) = σ a
  simp [Equiv.swap_apply_def, h1, h2]

private lemma xsLast_apply_left {d : Dim} {L : Side} (n : ℕ) (σ : Config d L) :
    xsLast n σ n = σ (n+1) := by
  show σ (Equiv.swap n (n+1) n) = σ (n+1)
  rw [Equiv.swap_apply_left]

private lemma xsLast_apply_right {d : Dim} {L : Side} (n : ℕ) (σ : Config d L) :
    xsLast n σ (n+1) = σ n := by
  show σ (Equiv.swap n (n+1) (n+1)) = σ n
  rw [Equiv.swap_apply_right]

private lemma first_fix {d : Dim} {L : Side} {n : ℕ} {U : Test d L} (hU : First n U)
    (σ : Config d L) : U (xsLast n σ) = U σ :=
  hU (xsLast n σ) σ (fun _ hi => xsLast_apply_of_lt n σ hi)

private lemma sum_last {d : Dim} {L : Side} (n : ℕ) (j : XsJ d L) (σ : Config d L) :
    ∑ a ∈ Finset.range n, feature (xsLast n σ a) j = ∑ a ∈ Finset.range n, feature (σ a) j :=
  Finset.sum_congr rfl fun a ha => by
    rw [xsLast_apply_of_lt n σ (Finset.mem_range.mp ha)]

private lemma double_eq {d : Dim} {L : Side} (n : ℕ) (j : XsJ d L) (U : Test d L)
    (τ : Config d L) :
    xsDouble n j U τ = U τ * ((∑ a ∈ Finset.range n, feature (τ a) j) - n * feature (τ n) j) *
      ((∑ a ∈ Finset.range n, feature (τ a) j) + feature (τ n) j
        - ((n:ℝ) + 1) * feature (τ (n+1)) j) := by
  simp only [xsDouble, xsInsert, xsSum, Finset.sum_range_succ]
  push_cast
  ring

private lemma half_cfg {d : Dim} {L : Side} {n : ℕ} (hH : xsHalf n)
    (hfeat : ∀ (c : XsSpin d L) (j : XsJ d L), |feature c j| = 1)
    (j : XsJ d L) (τ : Config d L) :
    ((∑ a ∈ Finset.range n, feature (τ a) j) - n * feature (τ n) j) *
      ((∑ a ∈ Finset.range n, feature (τ a) j) + feature (τ n) j
        - ((n:ℝ) + 1) * feature (τ (n+1)) j)
    = 2 * xsPairs n (fun a b => feature (τ a) j * feature (τ b) j)
      + ((n:ℝ) + 1) * (∑ a ∈ Finset.range n, feature (τ a) j)
        * (feature (τ n) j - feature (τ (n+1)) j) :=
  hH (fun a => feature (τ a) j) (fun a => hfeat (τ a) j)

public theorem XsAntisymmetric : Parisi.XsAntisymmetricStatement := by
  unfold Parisi.XsAntisymmetricStatement
  intro d L n hH hfeat j U hU
  unfold xsSymm
  intro σ
  have hU' := first_fix hU σ
  have hS := sum_last n j σ
  have hx := xsLast_apply_left n σ
  have hy := xsLast_apply_right n σ
  have h1 := half_cfg hH hfeat j σ
  have h2 := half_cfg hH hfeat j (xsLast n σ)
  rw [hS, hx, hy] at h2
  rw [double_eq n j U σ, double_eq n j U (xsLast n σ)]
  simp only [xsBlock]
  rw [hU', hS, hx, hy]
  linear_combination (U σ) * h1 + (U σ) * h2

end Parisi.ExchangeScore.Proofs
