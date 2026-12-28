module
public import Parisi.AuxPath.Statements.Walk

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial Parisi.AuxPath

private theorem measurable_cons_tail (d : Dim) (L : Side) (j : ℕ) (y : Vec d L) :
    Measurable (fun w : Hist d L j => (Fin.cons y w : Hist d L (j+1))) := by
  rw [measurable_pi_iff]
  intro i
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    exact measurable_const
  | succ k =>
    simp only [Fin.cons_succ]
    exact measurable_pi_apply k

private theorem allowed_tail {d : Dim} {L : Side} {j : ℕ} {F : Pay d L (j+1)} {b : ℝ}
    (hF : allowed F b) (y : Vec d L) : allowed (tailPay F y) b := by
  unfold allowed at hF ⊢
  obtain ⟨h0, hmeas, hb⟩ := hF
  refine ⟨h0, ?_, fun w σ => hb (Fin.cons y w) σ⟩
  have hm : Measurable (fun p : Hist d L j × Cube d L =>
      ((Fin.cons y p.1 : Hist d L (j+1)), p.2)) :=
    ((measurable_cons_tail d L j y).comp measurable_fst).prodMk measurable_snd
  exact hmeas.comp hm

private theorem tail_marks (d : Dim) (j : ℕ) :
    Fin.tail (fun i : Fin (j+1) => m d (j+1 - i.val)) = fun i : Fin j => m d (j - i.val) := by
  funext i
  simp only [Fin.tail, Fin.val_succ]
  congr 1
  omega

private theorem payout_cons {d : Dim} {L : Side} {j : ℕ} (H : Cube d L → ℝ) (s : ℝ)
    (x y : Vec d L) (F : Pay d L (j+1)) (t : ℝ) (w : Hist d L j)
    (hp : posAt s x (Fin.cons y w : Hist d L (j+1)) (j+1) =
      posAt s (advance s x y) w j) :
    payout H s x F t (Fin.cons y w) = payout H s (advance s x y) (tailPay F y) t w := by
  simp only [payout, tailPay, hp]

private theorem curve_split {d : Dim} {L : Side} {j : ℕ} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) (F : Pay d L (j+1)) (t : ℝ)
    (hp : ∀ (y : Vec d L) (w : Hist d L j),
      posAt s x (Fin.cons y w : Hist d L (j+1)) (j+1) = posAt s (advance s x y) w j) :
    curve H s x F t = logMean (iid (Torus d L)) (m d (j+1))
      (fun y => curve H s (advance s x y) (tailPay F y) t) := by
  have key : ∀ y : Vec d L,
      Cascade.markRec j (Fin.tail (fun i : Fin (j+1) => m d (j+1 - i.val)))
        (Fin.tail (fun _ : Fin (j+1) => iid (Torus d L)))
        (fun z => payout H s x F t (Fin.cons y z)) =
      curve H s (advance s x y) (tailPay F y) t := by
    intro y
    rw [tail_marks d j]
    unfold curve
    congr 1
    funext z
    exact payout_cons H s x y F t z (hp y z)
  conv_lhs => rw [curve]
  simp only [logMean, mass, Cascade.markRec, Fin.val_zero, Nat.sub_zero, key]

public theorem auxPathTail : Parisi.auxPathTailStatement := by
  intro hpos d L H s x j F b hF
  refine ⟨fun y => allowed_tail hF y, fun t => ?_⟩
  exact curve_split H s x F t (fun y w => hpos d L s x y j w j)

end Parisi.AuxPath.Proofs
