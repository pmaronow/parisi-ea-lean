module
public import Parisi.OddExpansion.Statements.Blend
import Mathlib.Tactic.Ring

public section
namespace Parisi
open Spatial

theorem oeListRules_of_scale (hs : oeListScaleStatement) : oeListRulesStatement := by
  intro X a b l k
  have hm : ∀ l k : List (ℝ × X), mass (oeMixList a b l k) = |a| * mass l + |b| * mass k := by
    intro s t
    rw [← (hs X s a).1, ← (hs X t b).1]
    simp only [oeMixList, mass, List.map_append, List.sum_append]
  refine ⟨?_, hm l k, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨u, hu, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨u, hu, rfl⟩
  · intro f
    rw [← (hs X l a).2.1 f, ← (hs X k b).2.1 f]
    simp only [oeMixList, evalList, List.map_append, List.sum_append]
  · intro P
    unfold oeMixList
    rw [List.filter_append, (hs X l a).2.2 P, (hs X k b).2.2 P]
    exact hm _ _

theorem oeRules_of_lists (hl : oeListRulesStatement) (hf : oeFormRulesStatement) :
    oeRulesStatement :=
  fun d L a b E G => ⟨hl _ a b E.children G.children, hl _ a b E.signals G.signals,
    hf d L a b E.correction G.correction⟩

theorem oeNodeMono_of_valid (hv : oeValidMonoStatement) : oeNodeMonoStatement := by
  intro d L N r n v R k u S hn hw hr h
  refine ⟨?_, ⟨hv d L _ n R k S hn hr h.2.1.1, h.2.1.2⟩, h.2.2.1, h.2.2.2.trans hw⟩
  intro G hg
  obtain ⟨⟨hG, hm⟩, he⟩ := h.1 G hg
  exact ⟨⟨hv d L G n R k S hn hr hG, hm⟩, he⟩

theorem oeRegularLinear_of_rules (hr : oeRulesStatement) : oeRegularLinearStatement :=
  fun d L a b E G p i F => (hr d L a b E G).1.2.2.1 (fun N => N.eval p i F)

theorem oePinLinear_of_correction (hr : oeRulesStatement) (hc : oeCorrectionLinearStatement)
    (hf : oeFormFirstStatement) : oePinLinearStatement := by
  intro p d L law a b E G k R hE hG i B F
  obtain ⟨hl, hs, hu⟩ := hr d L a b E G
  have he := hc p d L law i B k _ _ a b (hf d L _ k R hE) (hf d L _ k R hG) hu
  simp only [Expansion.pinnedAt, oeBlend]
  rw [hl.2.2.1, hs.2.2.1, he]
  ring

end Parisi
