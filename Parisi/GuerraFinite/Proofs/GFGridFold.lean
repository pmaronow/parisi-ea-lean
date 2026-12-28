module
public import Parisi.GuerraFinite.Statements.Corrections

namespace Parisi.GuerraFinite.Proofs

private theorem gridPhi_unfold (p : Parisi.Parameters) (ν : Parisi.OrderLaw)
    (g : List Parisi.UnitQ) :
    Parisi.gridPhi p ν g =
      Parisi.smooth 0
        (p.t * (g.foldr
          (fun (x : Parisi.UnitQ) (z : ℝ × (ℝ → ℝ)) =>
            (x.val, Parisi.smooth (ν.toMeasure.real (Set.Iic x)) (p.t * (z.1 - x.val)) z.2))
          (1, fun y : ℝ => Real.log (2 * Real.cosh y))).1)
        (g.foldr
          (fun (x : Parisi.UnitQ) (z : ℝ × (ℝ → ℝ)) =>
            (x.val, Parisi.smooth (ν.toMeasure.real (Set.Iic x)) (p.t * (z.1 - x.val)) z.2))
          (1, fun y : ℝ => Real.log (2 * Real.cosh y))).2 := rfl

private theorem gfFold_ofFn (p : Parisi.Parameters) (ν : Parisi.OrderLaw) :
    ∀ (r : ℕ) (q : Fin (r+1) → Parisi.UnitQ),
      (List.ofFn q).foldr
          (fun (x : Parisi.UnitQ) (z : ℝ × (ℝ → ℝ)) =>
            (x.val, Parisi.smooth (ν.toMeasure.real (Set.Iic x)) (p.t * (z.1 - x.val)) z.2))
          (1, fun y : ℝ => Real.log (2 * Real.cosh y)) =
        ((q 0).val, Parisi.gfRoll r (Parisi.Cascade.levels ν q) (Parisi.gfGap (Parisi.gfZ p q))
          (Parisi.smooth (ν.toMeasure.real (Set.Iic (q (Fin.last r))))
            (p.t * (1 - (q (Fin.last r)).val)) Parisi.Cascade.terminal))
  | 0, q => by
      simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
        Parisi.gfRoll]
      rfl
  | r+1, q => by
      have ih := gfFold_ofFn p ν r (fun i => q i.succ)
      have e1 : Fin.tail (Parisi.Cascade.levels ν q) =
          Parisi.Cascade.levels ν (fun i => q i.succ) := by
        funext j
        simp only [Parisi.Cascade.levels, Fin.tail, Fin.succ_castSucc]
      have e2 : Fin.tail (Parisi.gfGap (Parisi.gfZ p q)) =
          Parisi.gfGap (Parisi.gfZ p (fun i => q i.succ)) := by
        funext j
        simp only [Fin.tail, Parisi.gfGap, Parisi.gfZ, Fin.succ_castSucc]
      have e4 : Parisi.gfGap (Parisi.gfZ p q) 0 =
          p.t * ((q (Fin.succ 0)).val - (q 0).val) := by
        simp only [Parisi.gfGap, Parisi.gfZ, Fin.castSucc_zero, mul_sub]
      have e5 : Parisi.Cascade.levels ν q 0 = ν.toMeasure.real (Set.Iic (q 0)) := by
        simp only [Parisi.Cascade.levels, Fin.castSucc_zero]
      rw [List.ofFn_succ, List.foldr_cons, ih]
      simp only [Parisi.gfRoll, Fin.succ_last]
      rw [e1, e2, e4, e5]

public theorem GFGridFold : Parisi.GFGridFoldStatement := by
  unfold Parisi.GFGridFoldStatement
  intro p ν r q
  rw [gridPhi_unfold, gfFold_ofFn p ν r q]
  rfl

end Parisi.GuerraFinite.Proofs
