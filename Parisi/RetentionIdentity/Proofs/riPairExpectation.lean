module
public import Parisi.RetentionIdentity.Statements.Sampling

namespace Parisi.RetentionIdentity.Proofs

open Parisi Parisi.Local

private theorem ri_left_term {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (i : V)
    (f : Finset V → ℝ) (s : Finset V)
    (hb : i ∈ s → bernoulliMass a s = a * riOmit a i s) :
    bernoulliMass a s * riBit s i * f s =
      a * (if i ∈ s then riOmit a i s * f s else 0) := by
  by_cases h : i ∈ s
  · have hr : riBit s i = 1 := by
      unfold riBit
      simp only [h, ↓reduceIte]
    rw [hr, hb h]
    simp only [h, ↓reduceIte]
    ring
  · have hr : riBit s i = 0 := by
      unfold riBit
      simp only [h, ↓reduceIte]
    rw [hr]
    simp only [h, ↓reduceIte]
    ring

private theorem ri_pair_term {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (i : V)
    (f : Finset V → ℝ) (s : Finset V)
    (hf : i ∈ s → f (s.erase i) = f s)
    (hb1 : i ∈ s → bernoulliMass a s = a * riOmit a i s)
    (hb2 : i ∈ s → bernoulliMass a (s.erase i) = (1 - a) * riOmit a i s) :
    (if i ∈ s then bernoulliMass a s * f s +
        bernoulliMass a (s.erase i) * f (s.erase i) else 0) =
      if i ∈ s then riOmit a i s * f s else 0 := by
  by_cases h : i ∈ s
  · simp only [h, ↓reduceIte]
    rw [hf h, hb1 h, hb2 h]
    ring
  · simp only [h, ↓reduceIte]

public theorem riPairExpectation : Parisi.riPairExpectationStatement := by
  unfold Parisi.riPairExpectationStatement Parisi.riPairSplitStatement
    Parisi.riFactorsStatement Parisi.riIndependentStatement
  intro hsplit hfac V hV hD a i f hf
  have hb : ∀ s : Finset V, i ∈ s → bernoulliMass a s = a * riOmit a i s :=
    fun s h => (hfac V a i s h).2.1
  have hb2 : ∀ s : Finset V, i ∈ s →
      bernoulliMass a (s.erase i) = (1 - a) * riOmit a i s :=
    fun s h => (hfac V a i s h).2.2
  have hsum : ∑ s : Finset V, bernoulliMass a s * f s =
      ∑ s : Finset V, if i ∈ s then riOmit a i s * f s else 0 := by
    have h1 : ∑ s : Finset V, bernoulliMass a s * f s =
        ∑ s : Finset V, (if i ∈ s then bernoulliMass a s * f s +
          bernoulliMass a (s.erase i) * f (s.erase i) else 0) :=
      hsplit V i (fun s => bernoulliMass a s * f s)
    rw [h1]
    exact Finset.sum_congr rfl fun s _ => ri_pair_term a i f s (hf s) (hb s) (hb2 s)
  have hL : ∑ s : Finset V, bernoulliMass a s * riBit s i * f s =
      a * ∑ s : Finset V, if i ∈ s then riOmit a i s * f s else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => ri_left_term a i f s (hb s)
  rw [hsum]
  exact hL

end Parisi.RetentionIdentity.Proofs
