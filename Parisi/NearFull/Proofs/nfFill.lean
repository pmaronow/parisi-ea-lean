module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

public theorem nfFill : Parisi.nfFillStatement := by
  unfold Parisi.nfFillStatement
  intro p D r h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  have pw : ∀ n, ∃ α : ℝ, ∃ s : Finset (D n).V,
      (α ∈ Set.Ioo (1/2 : ℝ) 1 ∧ s.Nonempty) ∧
        (N ≤ n → Parisi.nfNear p (D n).K (r n) α s) := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨α, hα, s, hs, hnear⟩ := hN n hn
      exact ⟨α, s, ⟨hα, hs⟩, fun _ => hnear⟩
    · exact ⟨3/4, Finset.univ,
        ⟨Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, Finset.univ_nonempty⟩,
        fun h' => absurd h' hn⟩
  choose α s hs hnear using pw
  exact ⟨α, s, hs, Filter.eventually_atTop.mpr ⟨N, fun n hn => hnear n hn⟩⟩

end Parisi.NearFull.Proofs
