module
public import Parisi.ColumnSwap.Statements.Local

open Parisi.Spatial

namespace Parisi.ColumnSwap.Proofs

variable {d : Dim} {L : Side}

private theorem sum_subLeft {β : Type} [AddCommMonoid β] (c : Torus d L)
    (g : Torus d L → β) : ∑ w, g w = ∑ z, g (c - z) :=
  (Equiv.sum_comp (Equiv.subLeft c) g).symm

private theorem matrix_reflect_aux (r : Torus d L)
    (hF : ∀ C : Form d L, IsEven r C.value →
      ∀ (σ : Config d L) (a y : Torus d L), C.value (flipped σ a) y = C.value σ (a - r - y))
    (hK : ∀ (s a x y : Torus d L), convolve s true (a - x) (a - y) = convolve s true x y) :
    ∀ Q : Chain d L, (∀ C : Form d L, Factor.mult C ∈ Q → IsEven r C.value) →
      ∀ (σ : Config d L) (a x y : Torus d L),
        matrix Q (flipped σ a) true x y = matrix Q σ true (a - r - x) (a - r - y) := by
  intro Q
  induction Q with
  | nil =>
    intro _ σ a x y
    simp only [matrix, List.foldr_nil, identity, sub_right_inj]
  | cons f Q ih =>
    intro hQ σ a x y
    have hf : ∀ C : Form d L, f = Factor.mult C → IsEven r C.value :=
      fun C h => hQ C (by rw [h]; simp)
    have hfv : ∀ u v : Torus d L,
        factorValue true (flipped σ a) f u v = factorValue true σ f (a - r - u) (a - r - v) := by
      intro u v
      cases f with
      | conv s =>
        simp only [factorValue]
        exact (hK s (a - r) u v).symm
      | mult C =>
        have hR := hF C (hf C rfl) σ a u
        simp only [factorValue, diag]
        by_cases h : u = v
        · subst h
          simp [hR]
        · simp [h, sub_right_inj]
    have hQ' : ∀ C : Form d L, Factor.mult C ∈ Q → IsEven r C.value :=
      fun C h => hQ C (List.mem_cons_of_mem f h)
    show (∑ z, factorValue true (flipped σ a) f x z * matrix Q (flipped σ a) true z y)
      = ∑ w, factorValue true σ f (a - r - x) w * matrix Q σ true w (a - r - y)
    calc (∑ z, factorValue true (flipped σ a) f x z * matrix Q (flipped σ a) true z y)
        = ∑ z, factorValue true σ f (a - r - x) (a - r - z) *
            matrix Q σ true (a - r - z) (a - r - y) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [hfv, ih hQ' σ a z y]
      _ = ∑ w, factorValue true σ f (a - r - x) w * matrix Q σ true w (a - r - y) :=
          (sum_subLeft (a - r)
            (fun w => factorValue true σ f (a - r - x) w * matrix Q σ true w (a - r - y))).symm

public theorem csReflectChain : Parisi.csReflectChainStatement := by
  intro hForm hConv d L hd Q r n R hQ σ z y
  have hK : ∀ (s a x y : Torus d L), convolve s true (a - x) (a - y) = convolve s true x y :=
    fun s a x y => hConv hd s a x y
  have hF : ∀ C : Form d L, IsEven r C.value →
      ∀ (σ : Config d L) (a y : Torus d L), C.value (flipped σ a) y = C.value σ (a - r - y) :=
    fun C hC σ a y => (hForm C r).2 hC σ a y
  have hMult : ∀ C : Form d L, Factor.mult C ∈ Q → IsEven r C.value :=
    fun C h => (hQ C h).2
  have key := matrix_reflect_aux r hF hK Q hMult σ (z + z + r) z y
  have e1 : z + z + r - r - z = z := by abel
  have e2 : z + z + r - r - y = z + z - y := by abel
  rw [e1, e2] at key
  exact key

end Parisi.ColumnSwap.Proofs
