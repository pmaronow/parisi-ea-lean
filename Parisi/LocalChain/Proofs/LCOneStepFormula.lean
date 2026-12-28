module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem lc_diag_mul_identity {d : Dim} {L : Side} (c : Vec d L) :
    mul (diag c) (identity d L) = diag c := by
  funext x y
  simp only [mul, diag, identity]
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst h
      simp
    · simp [h]
  · intro z _ hz
    simp [Ne.symm hz]
  · intro h
    exact absurd (Finset.mem_univ x) h

private theorem lc_mul_diag {d : Dim} {L : Side} (T : Mat d L) (c : Vec d L) (x y : Torus d L) :
    mul T (diag c) x y = T x y * c y := by
  simp only [mul, diag]
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ y) h

private theorem lc_shift_to_origin {d : Dim} {L : Side} (s b x : Torus d L)
    (htr : ∀ u v z : Torus d L, convolve s false (u + z) (v + z) = convolve s false u v) :
    convolve s false x (x + b) = convolve s false 0 b := by
  have h := htr x (x + b) (-x)
  have e0 : x + -x = 0 := by abel
  have e1 : x + b + -x = b := by abel
  rw [e0, e1] at h
  exact h.symm

public theorem LCOneStepFormula : Parisi.LCOneStepFormulaStatement := by
  intro hConv d L hSF s b C σ x
  have htr : ∀ u v z : Torus d L, convolve s false (u + z) (v + z) = convolve s false u v :=
    (hConv s false (fun _ => hSF)).2.1
  simp only [matrix, List.foldr_cons, List.foldr_nil, factorValue]
  rw [lc_diag_mul_identity, lc_mul_diag, lc_shift_to_origin s b x htr]

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOneStepFormula : Parisi.LCOneStepFormulaStatement :=
  Parisi.LocalChain.Proofs.LCOneStepFormula
