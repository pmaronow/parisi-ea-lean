module
public import Parisi.ColumnSwap.Statements.Shorten

namespace Parisi.ColumnSwap.Proofs
open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem act_identity_eq (w : Vec d L) : act (identity d L) w = w := by
  funext x
  simp [act, identity]

private theorem act_diag_eq (c w : Vec d L) : act (diag c) w = fun x => c x * w x := by
  funext x
  simp [act, diag]

private theorem act_mul_eq (A B : Mat d L) (v : Vec d L) :
    act (mul A B) v = act A (act B v) := by
  funext x
  simp only [act, mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem foldr_act_eq (u : Bool) (σ : Config d L) (P : Chain d L)
    (M : Mat d L) (v : Vec d L) :
    act (P.foldr (fun f N => mul (factorValue u σ f) N) M) v =
      act (P.foldr (fun f N => mul (factorValue u σ f) N) (identity d L)) (act M v) := by
  induction P generalizing M v with
  | nil => simp [act_identity_eq]
  | cons f P ih =>
    simp only [List.foldr_cons]
    rw [act_mul_eq, ih, act_mul_eq]

private theorem mult_act_eq (u : Bool) (σ : Config d L) (C : Form d L) (w : Vec d L) :
    act ([Factor.mult C].foldr (fun f N => mul (factorValue u σ f) N) (identity d L)) w =
      fun x => C.value σ x * w x := by
  simp only [List.foldr_cons, List.foldr_nil, factorValue]
  rw [act_mul_eq, act_identity_eq, act_diag_eq]

public theorem csEndAction : Parisi.csEndActionStatement := by
  intro d L P C V U hU σ
  have hU' : U.value σ = fun z => C.value σ z * V.value σ z := funext fun z => hU σ z
  simp only [applyChain]
  rw [hU']
  simp only [matrix, List.foldr_append]
  rw [foldr_act_eq, mult_act_eq]

end Parisi.ColumnSwap.Proofs
