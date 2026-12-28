module
public import Parisi.Permutations.Statements.Swap
import Mathlib.Tactic.Ring

public section
namespace Parisi
open Local

theorem permRelabelValid : PermRelabelValidStatement := by
  intro V K π h
  exact ⟨fun i j => h.1 (π i) (π j), fun i j => h.2.1 (π i) (π j),
    fun i => h.2.2 (π i)⟩

theorem permSwapRate_of_exterior (hv : PermRelabelValidStatement)
    (hr : PermOrderedRateStatement) (hq : PermPairFactsStatement)
    (hs : PermSwapSupportStatement) (he : PermExteriorSumStatement) :
    PermSwapRateStatement := by
  intro p V _ _ K hK x y hxy
  let G := permSlope K (permRelabel K (Equiv.swap x y)) (pairQ p K)
  obtain ⟨hsym, hxx, hyy, hz, hout⟩ := hs V K (pairQ p K) x y hK (hq p V K).2.1
  rw [hr p V K _ hK (hv V K _ hK), he V G x y hxy hsym hxx hyy hz hout]
  have hc : (∑ j ∈ (Finset.univ.erase x).erase y, (G x j + G y j)) =
      transposition p K x y := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hjy, hjx⟩ := Finset.mem_erase.mp hj
    simp only [G, permSlope, permRelabel, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hjx).1 hjy]
    ring
  rw [hc]
  ring

theorem permSwapSign_of_rate (hv : PermRelabelValidStatement) (hs : PermSupportStatement)
    (hf : PermFreeRelabelStatement) (hr : PermSwapRateStatement) : PermSwapSignStatement := by
  intro hc p V _ _ K hK x y hxy
  have h := hs hc p V K (permRelabel K (Equiv.swap x y)) hK (hv V K _ hK)
  rw [hf p V K, sub_self, hr p V K hK x y hxy] at h
  exact nonneg_of_mul_nonneg_right h (half_pos p.ht)

theorem permWeightedSign_of_trace (hq : PermPairFactsStatement)
    (ht : PermTraceReductionStatement) : PermWeightedSignStatement := by
  intro hp p V _ _ _ K C hK hC hsign
  obtain ⟨_, hsym, hdiag, hb⟩ := hq p V K
  obtain ⟨_, hf, hs, _⟩ := hp p V K C hK hC
  exact ht p V K C hK hC hsym hdiag hb hf hs hsign

end Parisi
