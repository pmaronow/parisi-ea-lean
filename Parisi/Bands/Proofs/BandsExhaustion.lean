module
public import Parisi.Bands.Statements.Threshold

namespace Parisi.Bands.Proofs

open Filter Set Topology

private lemma bandsCut_pos (n : ℕ) : 0 < Parisi.bandsCut n := by
  unfold Parisi.bandsCut
  positivity

private lemma bandsCut_anti {m n : ℕ} (h : m ≤ n) :
    Parisi.bandsCut n ≤ Parisi.bandsCut m := by
  unfold Parisi.bandsCut
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmn : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h
    linarith
  exact one_div_le_one_div_of_le hm hmn

private lemma bandsCut_tendsto : Tendsto Parisi.bandsCut atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

public theorem BandsExhaustion : Parisi.BandsExhaustionStatement := by
  refine ⟨bandsCut_pos, ?_⟩
  intro r I
  refine ⟨?_, ?_⟩
  · intro m n hmn G hG j
    exact lt_of_le_of_lt (bandsCut_anti hmn) (hG j)
  · ext G
    constructor
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact fun j => lt_trans (bandsCut_pos n) (hn j)
    · intro hG
      have hev : ∀ᶠ n in atTop,
          ∀ j, Parisi.bandsCut n < G.toMeasure.real {x | x.val ∈ I j} := by
        refine Filter.eventually_all.mpr fun j => ?_
        exact Filter.Tendsto.eventually_lt_const (hG j) bandsCut_tendsto
      obtain ⟨n, hn⟩ := hev.exists
      exact mem_iUnion.mpr ⟨n, hn⟩

end Parisi.Bands.Proofs
