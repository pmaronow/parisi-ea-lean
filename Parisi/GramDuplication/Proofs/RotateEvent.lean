module
public import Parisi.GramDuplication.Statements.Pivot

namespace Parisi.GramDuplication.Proofs

open MeasureTheory Set Parisi

private def swapBlock {n : ℕ} (τ : Fin n ≃ Fin n) (B : Parisi.Block 1 n) : Parisi.Block 1 n :=
  fun a b => B (τ a) (τ b)

private lemma swap_val_eq {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    ((Equiv.swap (⟨0, hn⟩ : Fin n) i) j).val = Equiv.swap (0 : ℕ) i.val j.val := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff]

public theorem RotateEvent : Parisi.GramDuplication.RotateEventStatement := by
  unfold Parisi.GramDuplication.RotateEventStatement
  intro P n hn2 i hS A hA
  have hn : 0 < n := by omega
  have hb : Measurable (fun R : Arr => Parisi.block n R) := by
    unfold Parisi.block
    fun_prop
  have hR : ∀ a b : ℕ, Measurable (fun R : Arr => R a b) := by
    intro a b
    fun_prop
  have hd : Measurable (swapBlock (Equiv.swap (⟨0, hn⟩ : Fin n) i)) := by
    unfold swapBlock
    fun_prop
  have hblock : ∀ R : Arr,
      Parisi.block n (fun a b : ℕ => R (Equiv.swap (0 : ℕ) i.val a) (Equiv.swap (0 : ℕ) i.val b))
        = swapBlock (Equiv.swap (⟨0, hn⟩ : Fin n) i) (Parisi.block n R) := by
    intro R
    funext a b
    simp only [swapBlock, Parisi.block]
    rw [swap_val_eq hn i a, swap_val_eq hn i b]
  have hpre : Parisi.block n ⁻¹' (swapBlock (Equiv.swap (⟨0, hn⟩ : Fin n) i) ⁻¹' A)
      = (fun R : Arr => fun a b : ℕ => R (Equiv.swap (0 : ℕ) i.val a) (Equiv.swap (0 : ℕ) i.val b))
          ⁻¹' (Parisi.block n ⁻¹' A) := by
    ext R
    simp only [Set.mem_preimage]
    rw [hblock R]
  refine ⟨swapBlock (Equiv.swap (⟨0, hn⟩ : Fin n) i) ⁻¹' A, hd hA, ?_, ?_⟩
  · rw [hpre]
    exact hS.measureReal_preimage (hb hA).nullMeasurableSet
  · intro t ht j
    unfold Parisi.GramDuplication.link
    have hset : {R : Arr | R 0 j ∈ t}
        = (fun R : Arr => fun a b : ℕ => R (Equiv.swap (0 : ℕ) i.val a) (Equiv.swap (0 : ℕ) i.val b))
          ⁻¹' {R : Arr | R i.val (Equiv.swap (0 : ℕ) i.val j) ∈ t} := by
      ext R
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [Equiv.swap_apply_right, Equiv.swap_apply_self]
    have hY : MeasurableSet {R : Arr | R i.val (Equiv.swap (0 : ℕ) i.val j) ∈ t} :=
      hR i.val (Equiv.swap (0 : ℕ) i.val j) ht
    rw [hset, hpre, ← Set.preimage_inter]
    exact hS.measureReal_preimage ((hb hA).inter hY).nullMeasurableSet

end Parisi.GramDuplication.Proofs
