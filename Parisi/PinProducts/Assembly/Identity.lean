module
public import Parisi.PinProducts.Statements.Identity
public import Parisi.PinProducts.Statements.Numerator
public import Parisi.PinProducts.Statements.Edges
public import Parisi.PinProducts.Statements.Gaussian
public import Parisi.Spatial.Interface

public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

theorem PPSelectedTerm_of_values (block : PPBlockEvalStatement) (good : PPGoodValueStatement)
    (reorder : PPReorderStatement) : PPSelectedTermStatement := by
  intro p i d L B last w k S T R hB facts mw support tr iso j D cover sub
  by_cases same : PP.Same S D
  · rw [ite_eq_left same]
    obtain ⟨len, he⟩ := reorder p i d L B last k j S D same
    have eq : PP.changed p i B last w D = PP.changed p i B last w S := by
      unfold PP.changed
      rw [he]
    rw [eq, len]
    have h := block p i d L B last w k S facts mw support tr (fun l => (hB.1 l).1)
    refine ⟨h.1.const_mul _, ?_⟩
    rw [integral_const_mul, h.2, good p i d L B last w k S T R facts iso.2]
  · rw [ite_eq_right same]
    have h := block p i d L B last w j D facts mw support tr sub
    have hv : PP.value p i B last w D = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      rw [iso.1 j D cover same σ, zero_mul]
    refine ⟨h.1.const_mul _, ?_⟩
    rw [integral_const_mul, h.2, hv, mul_zero]

theorem PPFold_of_orders (sum : PPFiniteSumStatement) : PPFoldStatement := by
  intro p i d L B last w k S a rule expansion term
  let f := fun (r : PP.Order B) (e : Env d L) =>
    (-1:ℝ)^r.1 * PP.changed p i B last w (PP.sets r.2) e
  let v := fun r : PP.Order B => if PP.Same S (PP.sets r.2) then (-1:ℝ)^k * a else 0
  rw [← rule v a (fun _ _ => rfl)]
  apply sum _ _ _ _ f v
  · intro e
    rw [PP.target, expansion e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ =>
      mul_left_comm _ ((-1:ℝ)^r.1) (PP.blockTerm p i B last (PP.sets r.2) e)
  · intro r hr
    exact term r.1 (PP.sets r.2) (Finset.mem_filter.mp (Finset.mem_sigma.mp hr).2).2
      (fun l => (r.2 l).property.1)

theorem PPIdentity_of_selection (lik : Contracts.PinLikelihoodStatement)
    (model : PPNModelStatement) (gauss : PPGProductStatement) (select : PPESelectStatement)
    (inc : PPIncidentStatement) (ord : PPOrdersStatement) (term : PPSelectedTermStatement)
    (fold : PPFoldStatement) : PPIdentityStatement := by
  intro p
  obtain ⟨K, hK, integrate⟩ := gauss p
  refine ⟨K, hK, ?_⟩
  intro d hd L B k S T last hB
  obtain ⟨w, R, support, cost, pos, bad, good⟩ := select p d L B k S T hB
  obtain ⟨mw, fw, norm, tr⟩ := integrate d hd _ w
  obtain ⟨_, _, rule, expand⟩ := ord d L B k S T hB
  refine ⟨w, R, pos, cost, (inc p d L B w mw support).1, fw, norm, ?_⟩
  intro i
  have h := fold p i d L B last w k S (R * samples p i B B (fun _ => PP.chars T last))
    rule (fun e => expand p i last e (((model p i d L B).2 e).1 last))
    (term p i d L B last w k S T R hB (lik p d L B) mw support tr ⟨bad, good⟩)
  exact ⟨h.1, h.2.trans (mul_assoc _ _ _).symm⟩

end Parisi
