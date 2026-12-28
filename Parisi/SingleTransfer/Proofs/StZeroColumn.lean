module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.ST

variable {d : Dim} {L : Side}

private theorem fderiv_single_eq_zero_of_line {I : Type} [Fintype I] [DecidableEq I]
    (G : (I → ℝ) → ℝ)
    (x : I → ℝ) (i : I) (hG : ∀ t : ℝ, G (x + t • (Pi.single i (1 : ℝ) : I → ℝ)) = G x) :
    fderiv ℝ G x (Pi.single i (1 : ℝ)) = 0 := by
  by_cases hd : DifferentiableAt ℝ G x
  · have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.single i (1 : ℝ) : I → ℝ))
        (Pi.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : I → ℝ)).const_add x
    have hG0 : HasFDerivAt G (fderiv ℝ G x)
        ((fun t : ℝ => x + t • (Pi.single i (1 : ℝ) : I → ℝ)) 0) := by
      simpa using hd.hasFDerivAt
    have hcomp := hG0.comp_hasDerivAt (0 : ℝ) hline
    have hconst : (G ∘ fun t : ℝ => x + t • (Pi.single i (1 : ℝ) : I → ℝ)) = fun _ => G x :=
      funext hG
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (G x))
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

private theorem translated_line_const (Z : Finset (Col d L)) (f : Obs d L) (hU : Uses Z f)
    (a : Torus d L) (hinv : ∀ i, shiftCol (-a) (shiftCol a i) = i) (j : Col d L)
    (ha : a ∉ hits Z j) (w : W d L) (σ : X d L) (t : ℝ) :
    translated f a (w + t • (Pi.single j (1 : ℝ) : W d L)) σ = translated f a w σ := by
  have hz : ∀ i ∈ Z, shiftW a (w + t • (Pi.single j (1 : ℝ) : W d L)) i = shiftW a w i := by
    intro i hi
    have hne : shiftCol a i ≠ j := by
      intro h
      apply ha
      have hi' : shiftCol (-a) j = i := by
        rw [← h]
        exact hinv i
      show a ∈ Finset.univ.filter (fun b => shiftCol (-b) j ∈ Z)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hi']; exact hi⟩
    show (w + t • (Pi.single j (1 : ℝ) : W d L)) (shiftCol a i) = w (shiftCol a i)
    simp [hne]
  have hU' : f (shiftW a (w + t • (Pi.single j (1 : ℝ) : W d L))) = f (shiftW a w) :=
    hU _ _ hz
  show f (shiftW a (w + t • (Pi.single j (1 : ℝ) : W d L))) (shiftX a σ)
    = f (shiftW a w) (shiftX a σ)
  rw [hU']

public theorem StZeroColumn : Parisi.StZeroColumnStatement := by
  intro d L Z f b hU _hS a hinv j ha w σ
  exact fderiv_single_eq_zero_of_line (fun v => translated f a v σ) w j
    (fun t => translated_line_const Z f hU a hinv j ha w σ t)

end Parisi.SingleTransfer.Proofs
