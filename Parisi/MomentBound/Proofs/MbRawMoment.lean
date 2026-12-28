module
public import Parisi.MomentBound.Statements.Transfer

namespace Parisi.MomentBound.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma first_grad_pow (m : ℕ) :
    First 2 (fun σ : Config d L => (grad d L σ 0) ^ (2 * m)) := by
  intro σ τ h
  have hu : u σ 0 1 = u τ 0 1 := by
    funext x
    simp only [u, h 0 (by norm_num), h 1 (by norm_num)]
  have hg : grad d L σ 0 = grad d L τ 0 := by
    simp only [grad, raw, hu]
  simp only [hg]

private lemma u_mbFill_pin (q : MbPair d L)
    (h1 : ∀ x ∈ mbB d L, q.1 x = true) (h2 : ∀ x ∈ mbB d L, q.2 x = true)
    (x : Torus d L) (hx : x ∈ mbB d L) : u (mbFill q) 0 1 x = 1 := by
  simp [u, mbFill, h1 x hx, h2 x hx, sign]

private lemma mbX_eq_grad_pin (q : MbPair d L)
    (h1 : ∀ x ∈ mbB d L, q.1 x = true) (h2 : ∀ x ∈ mbB d L, q.2 x = true) :
    mbX d L (mbFill q) 0 = grad d L (mbFill q) 0 := by
  have hu0 : u (mbFill q) 0 1 0 = 1 :=
    u_mbFill_pin q h1 h2 0 (by simp [mbB])
  have hu1 : u (mbFill q) 0 1 (0 + unit d L) = 1 :=
    u_mbFill_pin q h1 h2 (0 + unit d L) (by simp [mbB])
  have hphi : phiDiff (unit d L) 0 1 (mbFill q) 0 = 0 := by
    show u (mbFill q) 0 1 0 - u (mbFill q) 0 1 (0 + unit d L) = 0
    rw [hu0, hu1, sub_self]
  simp only [mbX, row, grad, hphi, mul_zero, add_zero]

public theorem MbRawMoment : Parisi.MbRawMomentStatement := by
  intro p d L i m hlaw helig
  obtain ⟨w, -, -, hsupp, hexp⟩ := hlaw
  have hL := hexp _ helig.1
  have hR := hexp _ (first_grad_pow (d := d) (L := L) m)
  show expect p i (mbB d L) (mbU d L m) =
    expect p i (mbB d L) (fun σ => (grad d L σ 0) ^ (2 * m))
  rw [hL, hR]
  refine Finset.sum_congr rfl ?_
  intro q _
  by_cases hq : w q = 0
  · simp [hq]
  · have hp := hsupp q hq
    have h1 : ∀ x ∈ mbB d L, q.1 x = true := hp.1
    have h2 : ∀ x ∈ mbB d L, q.2 x = true := hp.2
    have hk : mbU d L m (mbFill q) = (grad d L (mbFill q) 0) ^ (2 * m) := by
      show |mbX d L (mbFill q) 0| ^ (2 * m) = _
      rw [mbX_eq_grad_pin q h1 h2]
      exact pow_abs_two_mul _
    simp only [hk]

end Parisi.MomentBound.Proofs
