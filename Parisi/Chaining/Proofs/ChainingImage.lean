module
public import Parisi.Chaining.Statements.Image

namespace Parisi.Chaining.Proofs

open Parisi

private noncomputable def chainEmbed {J T : Type} (h : T → J → ℝ) (v : T) :
    EuclideanSpace ℝ J :=
  WithLp.toLp 2 (h v)

private lemma chainEmbed_apply_rangeSplitting {J T : Type} (h : T → J → ℝ)
    (i : Set.range (chainEmbed h)) :
    chainEmbed h (Set.rangeSplitting (chainEmbed h) i) = (i : EuclideanSpace ℝ J) :=
  Set.apply_rangeSplitting (chainEmbed h) i

private lemma chainEmbed_cover {J T : Type} (h : T → J → ℝ) (v : T) :
    ∃ i : Set.range (chainEmbed h), h (Set.rangeSplitting (chainEmbed h) i) = h v := by
  refine ⟨Set.rangeFactorization (chainEmbed h) v, ?_⟩
  have hv' : chainEmbed h (Set.rangeSplitting (chainEmbed h)
      (Set.rangeFactorization (chainEmbed h) v)) = chainEmbed h v := by
    rw [chainEmbed_apply_rangeSplitting]
    rfl
  exact congrArg WithLp.ofLp hv'

private lemma chainEmbed_dist_sq {J T : Type} [Fintype J] (h : T → J → ℝ)
    (i j : Set.range (chainEmbed h)) :
    dist i j ^ 2 = Parisi.Local.sqNorm
      (h (Set.rangeSplitting (chainEmbed h) i) - h (Set.rangeSplitting (chainEmbed h) j)) := by
  have hd : dist i j = dist (chainEmbed h (Set.rangeSplitting (chainEmbed h) i))
      (chainEmbed h (Set.rangeSplitting (chainEmbed h) j)) :=
    (Subtype.dist_eq i j).trans (by
      rw [chainEmbed_apply_rangeSplitting, chainEmbed_apply_rangeSplitting])
  rw [hd, EuclideanSpace.dist_sq_eq]
  simp [Parisi.Local.sqNorm, chainEmbed, Real.dist_eq, sq_abs]

public theorem ChainingImage : Parisi.ChainingImageStatement := by
  unfold Parisi.ChainingImageStatement
  intro J T _ _ _ h
  refine ⟨Set.range (chainEmbed h), inferInstance, Set.rangeSplitting (chainEmbed h),
    (Set.finite_range (chainEmbed h)).to_subtype,
    (Set.range_nonempty (chainEmbed h)).to_subtype, chainEmbed_cover h, ?_⟩
  intro i j
  exact chainEmbed_dist_sq h i j

end Parisi.Chaining.Proofs
