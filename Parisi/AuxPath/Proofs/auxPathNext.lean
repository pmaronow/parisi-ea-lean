module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs

private theorem posAt_zero_aux {d : Parisi.Dim} {L : Parisi.Side} {j : ℕ}
    (s : ℝ) (x : Parisi.Spatial.Vec d L) (w : Parisi.AuxPath.Hist d L j) :
    Parisi.AuxPath.posAt s x w 0 = x := by
  funext a
  simp [Parisi.AuxPath.posAt]

private theorem nextAux_aux
    (hpos : Parisi.auxPathPositionStatement)
    (hws : Parisi.auxPathWalkScaleStatement)
    (hflat : Parisi.auxPathFlatStatement)
    (d : Parisi.Dim) (L : Parisi.Side) (han : Parisi.AuxPath.analytic d L)
    (H : Parisi.AuxPath.Cube d L → ℝ) (g : Parisi.Spatial.Vec d L → ℝ) (k : ℕ) :
    ∀ (j : ℕ) (x : Parisi.Spatial.Vec d L), j ≤ Parisi.Spatial.depth d → k < j →
      Parisi.AuxPath.walk H 1 j x (fun w _ => g (Parisi.AuxPath.posAt 1 x w (k+1))) =
        Parisi.AuxPath.walk H 1 j x (fun w _ =>
          Parisi.AuxPath.step H 1 (j-(k+1)) (Parisi.AuxPath.posAt 1 x w k)
            (fun y => g (Parisi.AuxPath.advance 1 (Parisi.AuxPath.posAt 1 x w k) y))) := by
  have hws' := hws hflat d L han
  induction k with
  | zero =>
    intro j x hj hk
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj' : j' ≤ Parisi.Spatial.depth d := Nat.le_of_succ_le hj
    have hidx : j' + 1 - (0 + 1) = j' := by omega

    have hfun : ∀ y : Parisi.Spatial.Vec d L,
        Parisi.AuxPath.tailPay
            (fun (w : Parisi.AuxPath.Hist d L (j'+1)) (_ : Parisi.AuxPath.Cube d L) =>
              g (Parisi.AuxPath.posAt 1 x w (0 + 1))) y =
          fun (_ : Parisi.AuxPath.Hist d L j') (_ : Parisi.AuxPath.Cube d L) =>
            g (Parisi.AuxPath.advance 1 x y) := by
      intro y
      funext w σ
      show g (Parisi.AuxPath.posAt 1 x (Fin.cons y w) (0 + 1)) = g (Parisi.AuxPath.advance 1 x y)
      rw [hpos d L 1 x y j' w 0, posAt_zero_aux]
    have hLHS : Parisi.AuxPath.walk H 1 (j'+1) x
        (fun w _ => g (Parisi.AuxPath.posAt 1 x w (0 + 1))) =
        Parisi.AuxPath.step H 1 j' x (fun y => g (Parisi.AuxPath.advance 1 x y)) := by
      show Parisi.AuxPath.step H 1 j' x (fun y => Parisi.AuxPath.walk H 1 j'
          (Parisi.AuxPath.advance 1 x y)
          (Parisi.AuxPath.tailPay
            (fun (w : Parisi.AuxPath.Hist d L (j'+1)) (_ : Parisi.AuxPath.Cube d L) =>
              g (Parisi.AuxPath.posAt 1 x w (0 + 1))) y)) = _
      refine congrArg (Parisi.AuxPath.step H 1 j' x) (funext fun y => ?_)
      rw [hfun y]
      exact (hws' H j' hj' (Parisi.AuxPath.advance 1 x y) (g (Parisi.AuxPath.advance 1 x y))).1

    have hconstR : (fun (w : Parisi.AuxPath.Hist d L (j'+1)) (_ : Parisi.AuxPath.Cube d L) =>
        Parisi.AuxPath.step H 1 (j'+1-(0+1)) (Parisi.AuxPath.posAt 1 x w 0)
          (fun y => g (Parisi.AuxPath.advance 1 (Parisi.AuxPath.posAt 1 x w 0) y))) =
        fun _ _ => Parisi.AuxPath.step H 1 j' x (fun y => g (Parisi.AuxPath.advance 1 x y)) := by
      funext w σ
      rw [hidx, posAt_zero_aux]
    have hRHS := (hws' H (j'+1) hj x
      (Parisi.AuxPath.step H 1 j' x (fun y => g (Parisi.AuxPath.advance 1 x y)))).1
    rw [hconstR, hRHS, hLHS]
  | succ k ih =>
    intro j x hj hk
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj' : j' ≤ Parisi.Spatial.depth d := Nat.le_of_succ_le hj
    have hk' : k < j' := by omega
    have hidx : j' + 1 - (k + 1 + 1) = j' - (k + 1) := by omega
    have hLHS : Parisi.AuxPath.walk H 1 (j'+1) x
        (fun w _ => g (Parisi.AuxPath.posAt 1 x w (k + 1 + 1))) =
        Parisi.AuxPath.step H 1 j' x (fun y => Parisi.AuxPath.walk H 1 j'
          (Parisi.AuxPath.advance 1 x y)
          (fun w _ => g (Parisi.AuxPath.posAt 1 (Parisi.AuxPath.advance 1 x y) w (k + 1)))) := by
      show Parisi.AuxPath.step H 1 j' x (fun y => Parisi.AuxPath.walk H 1 j'
          (Parisi.AuxPath.advance 1 x y)
          (Parisi.AuxPath.tailPay
            (fun (w : Parisi.AuxPath.Hist d L (j'+1)) (_ : Parisi.AuxPath.Cube d L) =>
              g (Parisi.AuxPath.posAt 1 x w (k + 1 + 1))) y)) = _
      refine congrArg (Parisi.AuxPath.step H 1 j' x) (funext fun y => ?_)
      have hf : Parisi.AuxPath.tailPay
            (fun (w : Parisi.AuxPath.Hist d L (j'+1)) (_ : Parisi.AuxPath.Cube d L) =>
              g (Parisi.AuxPath.posAt 1 x w (k + 1 + 1))) y =
          fun (w : Parisi.AuxPath.Hist d L j') (_ : Parisi.AuxPath.Cube d L) =>
            g (Parisi.AuxPath.posAt 1 (Parisi.AuxPath.advance 1 x y) w (k + 1)) := by
        funext w σ
        show g (Parisi.AuxPath.posAt 1 x (Fin.cons y w) (k + 1 + 1)) =
          g (Parisi.AuxPath.posAt 1 (Parisi.AuxPath.advance 1 x y) w (k + 1))
        rw [hpos d L 1 x y j' w (k + 1)]
      rw [hf]
    have hRHS : Parisi.AuxPath.walk H 1 (j'+1) x (fun w _ =>
        Parisi.AuxPath.step H 1 (j'+1-(k+1+1)) (Parisi.AuxPath.posAt 1 x w (k+1))
          (fun y => g (Parisi.AuxPath.advance 1 (Parisi.AuxPath.posAt 1 x w (k+1)) y))) =
        Parisi.AuxPath.step H 1 j' x (fun y => Parisi.AuxPath.walk H 1 j'
          (Parisi.AuxPath.advance 1 x y)
          (fun w _ => Parisi.AuxPath.step H 1 (j'-(k+1))
            (Parisi.AuxPath.posAt 1 (Parisi.AuxPath.advance 1 x y) w k)
            (fun z => g (Parisi.AuxPath.advance 1
              (Parisi.AuxPath.posAt 1 (Parisi.AuxPath.advance 1 x y) w k) z)))) := by
      show Parisi.AuxPath.step H 1 j' x (fun y => Parisi.AuxPath.walk H 1 j'
          (Parisi.AuxPath.advance 1 x y)
          (Parisi.AuxPath.tailPay
            (fun (w : Parisi.AuxPath.Hist d L (j'+1)) (_ : Parisi.AuxPath.Cube d L) =>
              Parisi.AuxPath.step H 1 (j'+1-(k+1+1))
                (Parisi.AuxPath.posAt 1 x w (k+1))
                (fun z => g (Parisi.AuxPath.advance 1 (Parisi.AuxPath.posAt 1 x w (k+1)) z))) y)) = _
      refine congrArg (Parisi.AuxPath.step H 1 j' x) (funext fun y => ?_)
      have hf : Parisi.AuxPath.tailPay
            (fun (w : Parisi.AuxPath.Hist d L (j'+1)) (_ : Parisi.AuxPath.Cube d L) =>
              Parisi.AuxPath.step H 1 (j'+1-(k+1+1))
                (Parisi.AuxPath.posAt 1 x w (k+1))
                (fun z => g (Parisi.AuxPath.advance 1 (Parisi.AuxPath.posAt 1 x w (k+1)) z))) y =
          fun (w : Parisi.AuxPath.Hist d L j') (_ : Parisi.AuxPath.Cube d L) =>
            Parisi.AuxPath.step H 1 (j'-(k+1))
              (Parisi.AuxPath.posAt 1 (Parisi.AuxPath.advance 1 x y) w k)
              (fun z => g (Parisi.AuxPath.advance 1
                (Parisi.AuxPath.posAt 1 (Parisi.AuxPath.advance 1 x y) w k) z)) := by
        funext w σ
        show Parisi.AuxPath.step H 1 (j'+1-(k+1+1))
            (Parisi.AuxPath.posAt 1 x (Fin.cons y w) (k+1))
            (fun z => g (Parisi.AuxPath.advance 1
              (Parisi.AuxPath.posAt 1 x (Fin.cons y w) (k+1)) z)) =
          Parisi.AuxPath.step H 1 (j'-(k+1))
            (Parisi.AuxPath.posAt 1 (Parisi.AuxPath.advance 1 x y) w k)
            (fun z => g (Parisi.AuxPath.advance 1
              (Parisi.AuxPath.posAt 1 (Parisi.AuxPath.advance 1 x y) w k) z))
        rw [hpos d L 1 x y j' w k, hidx]
      rw [hf]
    rw [hLHS, hRHS]
    exact congrArg (Parisi.AuxPath.step H 1 j' x)
      (funext fun y => ih j' (Parisi.AuxPath.advance 1 x y) hj' hk')

public theorem auxPathNext : Parisi.auxPathNextStatement := by
  unfold Parisi.auxPathNextStatement
  intro hpos hws hflat d L han H j hj x k hk g _ _
  exact nextAux_aux hpos hws hflat d L han H g k j x hj hk

end Parisi.AuxPath.Proofs
