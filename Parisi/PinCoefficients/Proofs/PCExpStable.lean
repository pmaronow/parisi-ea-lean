module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open scoped Classical
open Parisi Parisi.Spatial Parisi.PC

private theorem expFiber_coeff_eq {d : Dim} {L : Side} (p : Parameters) (i : System)
    (B : Finset (Torus d L)) (F : Spin (Torus d L) → ℝ) (e : Env d L)
    (β : B → ℕ) (q : ℕ) (hq : ∑ x, β x ≤ q)
    (hdeg : ∀ (j : ℕ) (A : Finset (Torus d L)) (D : ExpList B j),
      j ≤ ∑ x, expIdx B A D x) :
    Parisi.Spatial.coeff p i B F β e =
      Parisi.PC.expFiber B q (numerator p i B F e) (numerator p i B (fun _ => 1) e) β := by
  unfold Parisi.Spatial.coeff Parisi.PC.expFiber
  dsimp only
  have hsub : Finset.range (∑ x, β x + 1) ⊆ Finset.range (q + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub ?_]
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro D _
    have hiff : (∀ x : B, (if x.val ∈ A then (1:ℕ) else 0) +
        (∑ l, if x.val ∈ (D l).val then (1:ℕ) else 0) = β x) ↔ expIdx B A D = β := by
      constructor
      · intro h
        funext x
        exact h x
      · intro h x
        exact congrFun h x
    by_cases h : expIdx B A D = β
    · have h' := hiff.mpr h
      simp only [eq_true h, eq_true h', ↓reduceIte, expWeight]
    · have h' : ¬ (∀ x : B, (if x.val ∈ A then (1:ℕ) else 0) +
          (∑ l, if x.val ∈ (D l).val then (1:ℕ) else 0) = β x) :=
        fun hh => h (hiff.mp hh)
      simp only [eq_false h, eq_false h', ↓reduceIte]
  · intro j _ hj'
    apply Finset.sum_eq_zero
    intro A _
    apply Finset.sum_eq_zero
    intro D _
    have hne : ¬ (expIdx B A D = β) := by
      intro h
      have hd := hdeg j A D
      rw [h] at hd
      have hlt := Finset.mem_range.not.mp hj'
      omega
    simp only [eq_false hne, ↓reduceIte]

public theorem PCExpStable : Parisi.PCExpStableStatement := by
  intro p d L B hdeg i F e q β hq
  exact expFiber_coeff_eq (d := d) (L := L) p i B F e β q hq hdeg

end Parisi.PinCoefficients.Proofs
