module
public import Parisi.ExchangeScore.Statements.Rows

namespace Parisi.ExchangeScore.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma xsSlope_inl (p : Parameters) (x s : Torus d L) (i : Torus d L) :
    xsSlope p x s (.inl i) = 0 := by
  simp [xsSlope, xsVar]

private lemma mem_ext_ne {x y z : Torus d L} (hz : z ∈ xsExterior x y) :
    z ≠ x ∧ z ≠ y := by
  simp only [xsExterior, Finset.mem_erase] at hz
  exact ⟨hz.2.1, hz.1⟩

private lemma hit_term
    (hH : ∀ y z : Torus d L, y ≠ z → ∀ (σ : Config d L) (a b : ℕ),
      (∑ e, xsHit y z e * (edgeSign (σ a) e * edgeSign (σ b) e)) = u σ a b y * u σ a b z)
    (x y z : Torus d L) (hx : x ≠ z) (hy : y ≠ z) (σ : Config d L) (a b : ℕ) :
    (∑ e, (xsHit y z e - xsHit x z e) * (edgeSign (σ a) e * edgeSign (σ b) e))
      = (u σ a b y - u σ a b x) * u σ a b z := by
  have h1 := hH y z hy σ a b
  have h2 := hH x z hx σ a b
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib, h1, h2]

private lemma xsStar_sum
    (hH : ∀ y z : Torus d L, y ≠ z → ∀ (σ : Config d L) (a b : ℕ),
      (∑ e, xsHit y z e * (edgeSign (σ a) e * edgeSign (σ b) e)) = u σ a b y * u σ a b z)
    (x s : Torus d L) (σ : Config d L) (a b : ℕ) :
    (∑ e, xsStar x (x+s) e * (edgeSign (σ a) e * edgeSign (σ b) e))
      = (u σ a b (x+s) - u σ a b x) *
          ∑ z ∈ xsExterior x (x+s), xsDiff x (x+s) z * u σ a b z := by
  calc (∑ e, xsStar x (x+s) e * (edgeSign (σ a) e * edgeSign (σ b) e))
      = ∑ e, ∑ z ∈ xsExterior x (x+s),
          xsDiff x (x+s) z *
            ((xsHit (x+s) z e - xsHit x z e) * (edgeSign (σ a) e * edgeSign (σ b) e)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        unfold xsStar
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    _ = ∑ z ∈ xsExterior x (x+s), ∑ e,
          xsDiff x (x+s) z *
            ((xsHit (x+s) z e - xsHit x z e) * (edgeSign (σ a) e * edgeSign (σ b) e)) :=
        Finset.sum_comm
    _ = ∑ z ∈ xsExterior x (x+s),
          xsDiff x (x+s) z * ((u σ a b (x+s) - u σ a b x) * u σ a b z) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        obtain ⟨hzx, hzy⟩ := mem_ext_ne hz
        rw [← Finset.mul_sum, hit_term hH x (x+s) z hzx.symm hzy.symm σ a b]
    _ = (u σ a b (x+s) - u σ a b x) *
          ∑ z ∈ xsExterior x (x+s), xsDiff x (x+s) z * u σ a b z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring

public theorem XsCollect : Parisi.XsCollectStatement := by
  unfold Parisi.XsCollectStatement
  intro d L p x s hrow hslope hhit σ a b
  have hsum : (∑ j, xsSlope p x s j * (feature (σ a) j * feature (σ b) j))
      = ∑ e, p.t * xsStar x (x+s) e * (edgeSign (σ a) e * edgeSign (σ b) e) := by
    rw [Fintype.sum_sum_type]
    simp only [xsSlope_inl, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hslope e]
    simp only [feature, Sum.elim_inr]
  have hmul : (∑ e, p.t * xsStar x (x+s) e * (edgeSign (σ a) e * edgeSign (σ b) e))
      = p.t * ∑ e, xsStar x (x+s) e * (edgeSign (σ a) e * edgeSign (σ b) e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hr : row s a b σ x = ∑ z ∈ xsExterior x (x+s), xsDiff x (x+s) z * u σ a b z :=
    hrow σ a b
  rw [hsum, hmul, xsStar_sum hhit x s σ a b]
  simp only [pairScore, phiDiff, diff]
  rw [hr]
  ring

end Parisi.ExchangeScore.Proofs
