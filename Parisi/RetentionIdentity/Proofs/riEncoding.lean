module
public import Parisi.RetentionIdentity.Statements.Statistics

namespace Parisi.RetentionIdentity.Proofs

private lemma ri_sum_sub {V : Type} [Fintype V] [DecidableEq V] (s : Finset V) (g : V → ℝ) :
    ∑ j : s, g j.val = ∑ j : V, g j * Parisi.riBit s j := by
  rw [Finset.sum_coe_sort s g]
  simp [Parisi.riBit, mul_ite, Finset.sum_ite_mem]

private lemma ri_sum_sub_div {V : Type} [Fintype V] [DecidableEq V] (s : Finset V)
    (g : V → ℝ) (a : ℝ) :
    ∑ j : s, g j.val / a = ∑ j : V, g j * Parisi.riBit s j / a := by
  rw [← Finset.sum_div, ← Finset.sum_div, ri_sum_sub]

public theorem riEncoding : Parisi.riEncodingStatement := by
  unfold Parisi.riEncodingStatement
  intro V _ _ K a s i
  refine ⟨?_, ?_⟩
  · show ∑ j : s, K i.val j.val / a = ∑ j : V, K i.val j * Parisi.riBit s j / a
    exact ri_sum_sub_div s (K i.val) a
  · show ∑ j : s, (K i.val j.val / a) ^ 2 =
      ∑ j : V, (K i.val j ^ 2 / a) * Parisi.riBit s j / a
    have h := ri_sum_sub_div s (fun j => K i.val j ^ 2 / a) a
    exact (Finset.sum_congr rfl fun j _ => by ring).trans h

end Parisi.RetentionIdentity.Proofs
