module
public import Parisi.Support.Statements.Basis

namespace Parisi.Support.Proofs

open Filter Topology

private theorem real_nhds_iff_rat (a : ℝ) (s : Set ℝ) :
    s ∈ 𝓝 a ↔ ∃ b : ℚ × ℚ, a ∈ Set.Ioo (b.1 : ℝ) (b.2 : ℝ) ∧
      Set.Ioo (b.1 : ℝ) (b.2 : ℝ) ⊆ s := by
  constructor
  · intro hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨q₁, hq₁l, hq₁u⟩ := exists_rat_btwn (show a - ε < a by linarith)
    obtain ⟨q₂, hq₂l, hq₂u⟩ := exists_rat_btwn (show a < a + ε by linarith)
    refine ⟨(q₁, q₂), ⟨hq₁u, hq₂l⟩, ?_⟩
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    change (q₁ : ℝ) < y at hy1
    change y < (q₂ : ℝ) at hy2
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rintro ⟨b, hab, hsub⟩
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hab) hsub

private theorem signed_nhds_iff (x : Parisi.Signed) (s : Set Parisi.Signed) :
    s ∈ 𝓝 x ↔ ∃ b : ℚ × ℚ, x ∈ Parisi.supportInterval b ∧
      Parisi.supportInterval b ⊆ s := by
  constructor
  · intro hs
    rw [nhds_subtype, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨b, hxb, hbt⟩ := (real_nhds_iff_rat x.val t).mp ht
    refine ⟨b, ?_, ?_⟩
    · change x.val ∈ Set.Ioo (b.1 : ℝ) (b.2 : ℝ)
      exact hxb
    · intro y hy
      apply hts
      have hy' : y.val ∈ Set.Ioo (b.1 : ℝ) (b.2 : ℝ) := hy
      exact hbt hy'
  · rintro ⟨b, hxb, hbs⟩
    have hopen : IsOpen (Parisi.supportInterval b) :=
      isOpen_Ioo.preimage continuous_subtype_val
    exact Filter.mem_of_superset (hopen.mem_nhds hxb) hbs

public theorem SupportNeighborhood : Parisi.SupportNeighborhoodStatement := by
  unfold Parisi.SupportNeighborhoodStatement
  intro x
  refine Filter.hasBasis_iff.mpr ?_
  intro s
  exact signed_nhds_iff x s

end Parisi.Support.Proofs

public theorem Parisi.SupportNeighborhood : Parisi.SupportNeighborhoodStatement :=
  Parisi.Support.Proofs.SupportNeighborhood
