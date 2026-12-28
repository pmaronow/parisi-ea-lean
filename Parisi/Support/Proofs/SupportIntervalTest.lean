module
public import Parisi.Support.Statements.Basis

namespace Parisi.Support.Proofs

private theorem intervalTent_continuous (r s : ℝ) :
    Continuous (fun x : Parisi.Signed => max 0 (min 1 (min ((x : ℝ) - r) (s - (x : ℝ))))) :=
  continuous_const.max
    (continuous_const.min
      ((continuous_subtype_val.sub continuous_const).min
        (continuous_const.sub continuous_subtype_val)))

private def intervalTent (r s : ℝ) : C(Parisi.Signed, ℝ) :=
  ⟨fun x => max 0 (min 1 (min ((x : ℝ) - r) (s - (x : ℝ)))), intervalTent_continuous r s⟩

private theorem intervalTent_ne_zero_iff (r s x : ℝ) :
    max 0 (min 1 (min (x - r) (s - x))) ≠ 0 ↔ r < x ∧ x < s := by
  constructor
  · intro h
    have hpos : 0 < max 0 (min 1 (min (x - r) (s - x))) :=
      lt_of_le_of_ne (le_max_left _ _) (Ne.symm h)
    have h2 : 0 < min 1 (min (x - r) (s - x)) :=
      (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
    have h3 := lt_min_iff.mp h2
    have h4 := lt_min_iff.mp h3.2
    exact ⟨sub_pos.mp h4.1, sub_pos.mp h4.2⟩
  · rintro ⟨h1, h2⟩
    have hp : 0 < max 0 (min 1 (min (x - r) (s - x))) :=
      lt_max_of_lt_right
        (lt_min zero_lt_one (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)))
    exact hp.ne'

public theorem SupportIntervalTest : Parisi.SupportIntervalTestStatement := by
  intro b
  refine ⟨intervalTent (b.1 : ℝ) (b.2 : ℝ), ?_, ?_⟩
  · intro x
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · ext x
    simp only [Function.support, Set.mem_ofPred_eq, Parisi.supportInterval, Set.mem_preimage,
      Set.mem_Ioo, intervalTent, ContinuousMap.coe_mk]
    exact intervalTent_ne_zero_iff _ _ _

end Parisi.Support.Proofs

public theorem Parisi.SupportIntervalTest : Parisi.SupportIntervalTestStatement :=
  Parisi.Support.Proofs.SupportIntervalTest
