module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.AuxPath Parisi.Spatial MeasureTheory

private theorem measurable_consVec {d : Dim} {L : Side} {j : ℕ} (y : Vec d L) :
    Measurable (fun w : Hist d L j => (Fin.cons y w : Hist d L (j+1))) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp only [Fin.cons_zero]
    exact measurable_const
  · simp only [Fin.cons_succ]
    exact measurable_pi_apply i'

private theorem walk_succ {d : Dim} {L : Side} (H : Cube d L → ℝ) (s : ℝ) (j : ℕ)
    (x : Vec d L) (F : Pay d L (j+1)) :
    walk H s (j+1) x F =
      step H s j x (fun y => walk H s j (advance s x y) (tailPay F y)) := rfl

private theorem prefix_core {d : Dim} {L : Side}
    (hpos : Parisi.auxPathPositionStatement)
    (hW : ∀ (H : Cube d L → ℝ) (j : ℕ), j ≤ depth d → ∀ (x : Vec d L) (a : ℝ),
      walk H 1 j x (fun _ _ => a) = a ∧ ∀ B' : Cube d L → ℝ,
        walk H 1 j x (fun _ σ => a * B' σ) = a * walk H 1 j x (fun _ => B'))
    (hS : ∀ (H B : Cube d L → ℝ) (j : ℕ), j ≤ depth d → ∀ x,
      dOne H B j x = walk H 1 j x (fun _ => B))
    (H B : Cube d L → ℝ) (k : ℕ) :
    ∀ (j : ℕ) (x : Vec d L) (A : Hist d L j → ℝ), j ≤ depth d → k ≤ j → prefixOnly A k →
      walk H 1 j x (fun w σ => A w * B σ) =
        walk H 1 j x (fun w _ => A w * dOne H B (j-k) (posAt 1 x w k)) := by
  induction k with
  | zero =>
    intro j x A hj _ hA
    unfold prefixOnly at hA
    obtain ⟨hmeas, ⟨C, hC⟩, hpre⟩ := hA
    obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ w, A w = a :=
      ⟨A (fun _ => 0), fun w => hpre w _ (fun i hi => absurd hi (Nat.not_lt_zero _))⟩
    have hAeq : A = fun _ => a := funext ha
    subst hAeq
    have hpos0 : ∀ w : Hist d L j, posAt 1 x w 0 = x := by
      intro w
      funext b
      simp [posAt]
    simp only [Nat.sub_zero, hpos0]
    rw [(hW H j hj x a).2 B, ← hS H B j hj x]
    exact (hW H j hj x (a * dOne H B j x)).1.symm
  | succ k ih =>
    intro j x A hj hkj hA
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj' : j' ≤ depth d := by omega
    have hk' : k ≤ j' := by omega
    have hsub : j' + 1 - (k + 1) = j' - k := by omega
    rw [walk_succ, walk_succ, hsub]
    refine congrArg (step H 1 j' x) ?_
    funext y
    have hAy : prefixOnly (fun w' : Hist d L j' => A (Fin.cons y w')) k := by
      unfold prefixOnly at hA ⊢
      obtain ⟨hmeas, ⟨C, hC⟩, hpre⟩ := hA
      have hagree : ∀ (w w' : Hist d L j'), (∀ i : Fin j', i.val < k → w i = w' i) →
          ∀ i : Fin (j'+1), i.val < k+1 →
            (Fin.cons y w : Hist d L (j'+1)) i = (Fin.cons y w' : Hist d L (j'+1)) i := by
        intro w w' hw i
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro _
          rfl
        · intro hi'
          have h1 : i'.val < k := by
            rw [Fin.val_succ] at hi'
            omega
          simp only [Fin.cons_succ]
          exact hw i' h1
      exact ⟨hmeas.comp (measurable_consVec y), ⟨C, fun w' => hC _⟩,
        fun w w' hw => hpre (Fin.cons y w) (Fin.cons y w') (hagree w w' hw)⟩
    have IH := ih j' (advance 1 x y) (fun w' => A (Fin.cons y w')) hj' hk' hAy
    calc walk H 1 j' (advance 1 x y) (tailPay (fun w σ => A w * B σ) y)
        = walk H 1 j' (advance 1 x y) (fun w' σ => A (Fin.cons y w') * B σ) := rfl
      _ = walk H 1 j' (advance 1 x y)
            (fun w' _ => A (Fin.cons y w') * dOne H B (j' - k) (posAt 1 (advance 1 x y) w' k)) :=
          IH
      _ = walk H 1 j' (advance 1 x y)
            (fun w' _ => A (Fin.cons y w') * dOne H B (j' - k) (posAt 1 x (Fin.cons y w') (k+1))) := by
          congr 1
          funext w' σ
          rw [hpos d L 1 x y j' w' k]
      _ = walk H 1 j' (advance 1 x y)
            (tailPay (fun w _ => A w * dOne H B (j' - k) (posAt 1 x w (k+1))) y) := rfl

public theorem auxPathPrefix : Parisi.auxPathPrefixStatement := by
  unfold Parisi.auxPathPrefixStatement
  intro hpos hscale hflat d L hA hsf H B j hj x k hkj A hAk
  unfold scalarFacts at hsf
  exact prefix_core (d := d) (L := L) hpos (hscale hflat d L hA)
    (fun H' B' j' hj' x' => hsf.2.1 H' B' j' hj' x') H B k j x A hj hkj hAk

end Parisi.AuxPath.Proofs
