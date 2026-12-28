module
public import Parisi.CavityApproximation.Statements.LimitDerivative

namespace Parisi.CavityApproximation.Proofs

private theorem caForward_lip (f : ℝ → ℝ) (hl : LipschitzWith 1 (deriv f))
    (x s : ℝ) (hs : x ≤ s) :
    |deriv f s - deriv f x| ≤ s - x := by
  have h := hl.dist_le_mul s x
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  rwa [abs_of_nonneg (sub_nonneg.mpr hs)] at h

private theorem caForward_quot_eq (A c u : ℝ) (hu : 0 < u) :
    A / u - c = (A - u * c) / u := by
  field_simp

public theorem caForward : Parisi.caForwardStatement := by
  unfold Parisi.caForwardStatement
  intro hQ f hf x u hu
  unfold Parisi.caQuadUpperStatement at hQ
  unfold Parisi.caRegular at hf
  obtain ⟨hd, -, hl⟩ := hf
  unfold Parisi.caQuot
  have hfd : ∀ s, HasDerivAt f (deriv f s) s := fun s => (hd s).hasDerivAt

  have hr : ∀ s, HasDerivAt (fun t => f t - t * deriv f x) (deriv f s - 1 * deriv f x) s :=
    fun s => (hfd s).sub ((hasDerivAt_id' s).mul_const (deriv f x))
  have hg : ∀ s, HasDerivAt (fun t => t * deriv f x - f t) (1 * deriv f x - deriv f s) s :=
    fun s => ((hasDerivAt_id' s).mul_const (deriv f x)).sub (hfd s)
  have hdr : ∀ s, x ≤ s → deriv (fun t => f t - t * deriv f x) s ≤ s - x := by
    intro s hs
    rw [(hr s).deriv]
    have h1 := abs_le.mp (caForward_lip f hl x s hs)
    linarith [h1.2]
  have hdg : ∀ s, x ≤ s → deriv (fun t => t * deriv f x - f t) s ≤ s - x := by
    intro s hs
    rw [(hg s).deriv]
    have h1 := abs_le.mp (caForward_lip f hl x s hs)
    linarith [h1.1]
  have hQr := hQ (fun t => f t - t * deriv f x) x
    (fun s => (hr s).differentiableAt) hdr u hu
  have hQg := hQ (fun t => t * deriv f x - f t) x
    (fun s => (hg s).differentiableAt) hdg u hu
  have hQr' : (f (x + u) - (x + u) * deriv f x) - (f x - x * deriv f x) ≤ u ^ 2 / 2 := hQr
  have hQg' : ((x + u) * deriv f x - f (x + u)) - (x * deriv f x - f x) ≤ u ^ 2 / 2 := hQg
  have e1 : (x + u) * deriv f x = x * deriv f x + u * deriv f x := by ring
  have key : |f (x + u) - f x - u * deriv f x| ≤ u ^ 2 / 2 := by
    rw [abs_le]
    constructor
    · linarith [hQg', e1]
    · linarith [hQr', e1]
  rw [caForward_quot_eq (f (x + u) - f x) (deriv f x) u hu, abs_div, abs_of_pos hu,
    div_le_iff₀ hu]
  nlinarith [key]

end Parisi.CavityApproximation.Proofs
