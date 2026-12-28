module
public import Parisi.NearFull.Statements.Rows

namespace Parisi.NearFull.Proofs

private theorem nfMean_compl_sum {V : Type} [Fintype V] [DecidableEq V] (s : Finset V)
    (b : V → ℝ) (c : ℝ) (h : ∀ i ∉ s, b i = c) :
    ∑ i ∈ sᶜ, b i = ((Fintype.card V - s.card : ℕ) : ℝ) * c := by
  have hc : ∀ i ∈ sᶜ, b i = c := fun i hi => h i (Finset.mem_compl.mp hi)
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_compl, nsmul_eq_mul]

public theorem nfMean : Parisi.nfMeanStatement := by
  unfold Parisi.nfMeanStatement
  intro V _ _ s hs a b c hab hout
  classical
  have hcard : 0 < s.card := Finset.card_pos.mpr hs
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos).ne'
  have hle : s.card ≤ Fintype.card V := Finset.card_le_univ s
  have h1 : ∑ x ∈ s, b x = ∑ i : s, a i := by
    rw [← Finset.sum_coe_sort s b]
    simp only [hab]
  have h2 : ∑ x ∈ sᶜ, b x = ((Fintype.card V - s.card : ℕ) : ℝ) * c :=
    nfMean_compl_sum s b c hout
  have hcast : ((Fintype.card V - s.card : ℕ) : ℝ) = (Fintype.card V : ℝ) - s.card := by
    rw [Nat.cast_sub hle]
  have htot : ∑ x, b x = (∑ i : s, a i) + ((Fintype.card V : ℝ) - s.card) * c := by
    rw [← Finset.sum_add_sum_compl s b, h1, h2, hcast]
  unfold Parisi.mean Parisi.nfFraction
  rw [htot, Fintype.card_coe]
  field_simp

end Parisi.NearFull.Proofs
