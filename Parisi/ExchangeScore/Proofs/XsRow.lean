module
public import Parisi.ExchangeScore.Statements.Rows

namespace Parisi.ExchangeScore.Proofs

open Parisi

variable {d : Dim} {L : Side}

private lemma torusDist_add_self (x s : Torus d L) :
    torusDist x (x + s) = torusDist 0 s := by
  unfold torusDist
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [show x i - (x i + s i) = 0 - s i by ring,
    show x i + s i - x i = s i - 0 by ring]

private lemma sum_split_erase (f : Torus d L → ℝ) (x y : Torus d L) (hxy : x ≠ y) :
    ∑ w, f w = ∑ w ∈ (Finset.univ.erase x).erase y, f w + f x + f y := by
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ x),
    ← Finset.sum_erase_add (Finset.univ.erase x) f hy]
  ring

private lemma key_row (K : Torus d L → Torus d L → ℝ) (U : Torus d L → ℝ)
    (x y : Torus d L) (hxy : x ≠ y) (hsym : ∀ a b, K a b = K b a)
    (hdiag : ∀ a, K a a = 0) (c : ℝ) (hc : K x y = c) :
    (∑ w, K x w * U w - ∑ w, K y w * U w) + c * (U x - U y) =
      ∑ z ∈ (Finset.univ.erase x).erase y, (K x z - K y z) * U z := by
  have h1 : ∑ w, K x w * U w =
      ∑ z ∈ (Finset.univ.erase x).erase y, K x z * U z + K x x * U x + K x y * U y :=
    sum_split_erase (fun w => K x w * U w) x y hxy
  have h2 : ∑ w, K y w * U w =
      ∑ z ∈ (Finset.univ.erase x).erase y, K y z * U z + K y x * U x + K y y * U y :=
    sum_split_erase (fun w => K y w * U w) x y hxy
  have h3 : ∑ z ∈ (Finset.univ.erase x).erase y, (K x z - K y z) * U z =
      ∑ z ∈ (Finset.univ.erase x).erase y, K x z * U z -
        ∑ z ∈ (Finset.univ.erase x).erase y, K y z * U z := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => sub_mul _ _ _
  rw [h1, h2, h3, hdiag x, hdiag y, hsym y x, hc]
  ring

public theorem XsRow : Parisi.XsRowStatement := by
  intro d L hK x s hs σ a b
  obtain ⟨hsym, -, hdiag⟩ := hK
  have hxy : x ≠ x + s := by
    intro h
    apply hs
    calc s = x + s - x := by abel
      _ = x - x := by rw [← h]
      _ = 0 := sub_self x
  have hc : torusK d L x (x + s) = torusK d L 0 s := by
    simp only [torusK, torusDist_add_self]
  exact key_row (torusK d L) (u σ a b) x (x + s) hxy hsym hdiag (torusK d L 0 s) hc

end Parisi.ExchangeScore.Proofs
