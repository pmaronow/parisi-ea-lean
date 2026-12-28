module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

private lemma plHalf_pointwise (g v t c dd q : ℝ) (hg : 0 < g) (hv : 0 ≤ v) (hdd : 0 < dd)
    (hpt : v ≤ t * c / (2 * dd)) (hsz : q ^ 2 * t * c ≤ g * dd) :
    q ^ 2 * (v / (g + v)) ≤ 1 / 2 := by
  have hgv : 0 < g + v := by linarith
  have hne : g + v ≠ 0 := hgv.ne'
  have h2dd : 0 < 2 * dd := by linarith
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hr0 : 0 ≤ v / (g + v) := div_nonneg hv hgv.le

  have hr : v / (g + v) * (g + v) = v := div_mul_cancel₀ v hne
  have hrg : v / (g + v) * g ≤ v := by
    have h1 : v / (g + v) * (g + v) = v / (g + v) * g + v / (g + v) * v := by ring
    have h2 : 0 ≤ v / (g + v) * v := mul_nonneg hr0 hv
    linarith

  have hv2 : v * (2 * dd) ≤ t * c := (le_div_iff₀ h2dd).mp hpt
  have h3 : q ^ 2 * (v * (2 * dd)) ≤ q ^ 2 * (t * c) := mul_le_mul_of_nonneg_left hv2 hq2
  have h3' : q ^ 2 * v * (2 * dd) ≤ g * dd := by
    have e1 : q ^ 2 * v * (2 * dd) = q ^ 2 * (v * (2 * dd)) := by ring
    have e2 : q ^ 2 * (t * c) = q ^ 2 * t * c := by ring
    linarith
  have h4 : q ^ 2 * v ≤ g / 2 := by
    have e3 : g / 2 * (2 * dd) = g * dd := by ring
    refine le_of_mul_le_mul_right ?_ h2dd
    linarith

  have h8 : q ^ 2 * (v / (g + v) * g) ≤ q ^ 2 * v := mul_le_mul_of_nonneg_left hrg hq2
  have h9 : g * (q ^ 2 * (v / (g + v))) ≤ g * (1 / 2) := by
    have e4 : g * (q ^ 2 * (v / (g + v))) = q ^ 2 * (v / (g + v) * g) := by ring
    have e5 : g * (1 / 2) = g / 2 := by ring
    linarith
  exact le_of_mul_le_mul_left h9 hg

public theorem plHalf : Parisi.plHalfStatement := by
  unfold Parisi.plHalfStatement
  intro hPV hNN hSc p d L B q hsize y
  have hsc := hSc p.γ (Parisi.plV p B y) p.hγ (hNN p d L B y)
  have hr2 : Parisi.plRadius p.γ (Parisi.plV p B y) ^ 2
      = Parisi.plV p B y / (p.γ + Parisi.plV p B y) := hsc.2.2.2.2.2
  have hdd : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
  have hpt := hPV p d L B y
  have hA : q ^ 2 * (Parisi.plV p B y / (p.γ + Parisi.plV p B y)) ≤ 1 / 2 :=
    plHalf_pointwise p.γ (Parisi.plV p B y) p.t (B.card : ℝ) (d.val : ℝ) q
      p.hγ (hNN p d L B y) hdd hpt hsize
  have hsq : q ^ 2 * Parisi.plRadii p B y ^ 2 ≤ 1 / 2 := by
    unfold Parisi.plRadii
    rw [hr2]
    exact hA
  refine ⟨hsq, ?_⟩
  by_contra hcon
  have hcon' : 1 ≤ q * Parisi.plRadii p B y := not_lt.mp hcon
  have h1 : 1 ≤ (q * Parisi.plRadii p B y) ^ 2 := by nlinarith
  have h2 : (q * Parisi.plRadii p B y) ^ 2 = q ^ 2 * Parisi.plRadii p B y ^ 2 := by ring
  linarith

end Parisi.PinLikelihood.Proofs
