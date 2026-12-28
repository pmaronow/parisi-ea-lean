module
public import Parisi.Permutations.Statements.Rate
import Mathlib.Tactic.Ring

public section
namespace Parisi
open Local

theorem permDoubleCount_of_fibers (hc : PermEdgeCountStatement)
    (hs : PermEdgeSelectStatement) : PermDoubleCountStatement := by
  intro V _ _ f G hd he
  simp_rw [hs V f G hd he]
  rw [Finset.sum_comm_cycle, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [← Finset.sum_mul, hc V e]

theorem permBondFacts : PermBondFactsStatement := by
  intro p V K hK
  have entry (e : Edge V) (i j : V) (h : e.val = Sym2.mk i j) :
      permBonds p K e = p.t * K i j := by
    unfold permBonds edgeEntry
    rw [h, Sym2.lift_mk]
    change p.t * ((K i j + K j i) / 2) = _
    rw [hK.1 j i]
    ring
  refine ⟨fun e => ?_, entry⟩
  obtain ⟨⟨i, j⟩, h⟩ := Sym2.mk_surjective e.val
  rw [entry e i j h.symm]
  exact mul_nonneg p.ht.le (hK.2.1 i j)

theorem permOrderedRate_of_doubleCount (hdouble : PermDoubleCountStatement)
    (hb : PermBondFactsStatement) (hm : PermEdgeMomentStatement) :
    PermOrderedRateStatement := by
  intro p V _ _ K L hK hL
  let f := fun e => (permBonds p L e - permBonds p K e) / 2 *
    (1 - edgeMoment (fun _ : V => p.γ) (permBonds p K) e)
  let G := fun i j => p.t / 2 * permSlope K L (pairQ p K) i j
  have hd (i : V) : G i i = 0 := by simp [G, permSlope, hK.2.2, hL.2.2]
  have he (e : Edge V) (i j : V) (h : e.val = Sym2.mk i j) : f e = G i j := by
    unfold f G permSlope
    rw [(hb p V L hL).2 e i j h, (hb p V K hK).2 e i j h, (hm p V K e i j h).2]
    ring
  have hsum := hdouble V f G hd he
  simp only [G, ← Finset.mul_sum] at hsum
  unfold varianceRate
  simp only [sub_zero, one_mul, zero_mul, add_zero]
  change (∑ e, f e) = _
  calc
    _ = (2 * ∑ e, f e) / 2 := by ring
    _ = _ := by rw [← hsum]; ring

theorem permSupport_of_concavity (hb : PermBondFactsStatement) : PermSupportStatement := by
  intro hc p V _ _ K L hK hL
  exact ((hc V (fun _ => p.γ) (fun _ => p.hγ.le)).2.2 (permBonds p K) (permBonds p L)
    (hb p V K hK).1 (hb p V L hL).1).1

end Parisi
