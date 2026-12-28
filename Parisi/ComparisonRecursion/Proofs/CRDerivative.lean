module
public import Parisi.ComparisonRecursion.Statements.Path

namespace Parisi.ComparisonRecursion.Proofs

open MeasureTheory Set
open Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma along_const_mul_aux (p : Parameters) (i : Parisi.Spatial.System)
    (B : Finset (Torus d L)) (x s : Torus d L) (c : ℝ) (G : Test d L) (θ : ℝ) :
    Parisi.Spatial.along p i B x s (fun σ => c * G σ) θ =
      c * Parisi.Spatial.along p i B x s G θ := by
  unfold Parisi.Spatial.along Parisi.Spatial.markedAverage
  simp only [integral_const_mul]

private lemma sf_deriv_aux (p : Parameters) (C : ℝ)
    (hsf : Parisi.Spatial.scoreFacts p C d L)
    (i : Parisi.Spatial.System) (B : Finset (Torus d L)) (x s : Torus d L) (hs : s ≠ 0)
    (n : ℕ) (U : Test d L) (hn : 1 ≤ n) (hU : First n U) (θ : ℝ)
    (hθ : θ ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (Parisi.Spatial.along p i B x s U)
      (p.t * Parisi.Spatial.along p i B x s
        (fun σ => U σ * Parisi.Spatial.score n x s σ) θ) (Icc (0:ℝ) 1) θ :=
  ((hsf i B x s hs).1 n U hn hU).2.1 θ hθ

private lemma sf_zero_aux (p : Parameters) (C : ℝ)
    (hsf : Parisi.Spatial.scoreFacts p C d L)
    (i : Parisi.Spatial.System) (B : Finset (Torus d L)) (x s : Torus d L) (hs : s ≠ 0)
    (n : ℕ) (U : Test d L) (hn : 1 ≤ n) (hU : First n U) :
    Parisi.Spatial.along p i B x s U 0 = Parisi.Spatial.expect p i B U :=
  ((hsf i B x s hs).1 n U hn hU).2.2.1

private lemma sf_one_aux (p : Parameters) (C : ℝ)
    (hsf : Parisi.Spatial.scoreFacts p C d L)
    (i : Parisi.Spatial.System) (B : Finset (Torus d L)) (x s : Torus d L) (hs : s ≠ 0)
    (n : ℕ) (U : Test d L) (hn : 1 ≤ n) (hU : First n U)
    (hx : x ∉ B) (hxs : x + s ∉ B) :
    Parisi.Spatial.along p i B x s U 1 =
      Parisi.Spatial.expect p i B (Parisi.Spatial.swapTest x (x + s) U) :=
  ((hsf i B x s hs).1 n U hn hU).2.2.2 hx hxs

private lemma crJet_succ_aux (p : Parameters) (n : ℕ) (b s : Torus d L) (F : Test d L)
    (j : ℕ) :
    crJet p n b s F (j + 1) =
      fun σ => p.t * (crJet p n b s F j σ * Parisi.Spatial.score (n + 2 * j) b s σ) :=
  rfl

public theorem CRDerivative : Parisi.CRDerivativeStatement := by
  intro hW0
  have hW : CRWords := hW0
  intro p d L B c A K m n v R hcase b s F hmove hadm
  obtain ⟨_, _, _, hsf⟩ := hcase.data.scoreB
  have hn : 1 ≤ n := by
    obtain ⟨⟨_, _, h, _⟩, _, _, _⟩ := hcase.ext
    exact h
  have hjets : ∀ j ≤ 2 * m, First (n + 2 * j) (crJet p n b s F j) := fun j hj =>
    hW.first d L (n + 2 * j) (v + 2 * j) (R + 1) (crM p n m ^ j) (crJet p n b s F j)
      (hW.jets p d L hcase.data.geo n v R m B b s F hmove hadm j hj)
  have hF : First n F := hjets 0 (Nat.zero_le _)
  have hs : s ≠ 0 := hmove.ne
  have hj0 : crJet p n b s F 0 = F := rfl
  refine ⟨?_, fun j hj => ⟨?_, fun θ hθ => ?_⟩⟩
  · have e1 := sf_one_aux p _ hsf Parisi.Spatial.System.original B b s hs n F hn hF
      hmove.left hmove.right
    have e2 := sf_one_aux p _ hsf Parisi.Spatial.System.auxiliary B b s hs n F hn hF
      hmove.left hmove.right
    unfold crPath crDiff
    rw [hj0, e1, e2]
  · have hn2 : 1 ≤ n + 2 * j := by omega
    have hU := hjets j hj.le
    have z1 := sf_zero_aux p _ hsf Parisi.Spatial.System.original B b s hs
      (n + 2 * j) (crJet p n b s F j) hn2 hU
    have z2 := sf_zero_aux p _ hsf Parisi.Spatial.System.auxiliary B b s hs
      (n + 2 * j) (crJet p n b s F j) hn2 hU
    unfold crPath crDiff
    rw [z1, z2]
  · have hn2 : 1 ≤ n + 2 * j := by omega
    have hU := hjets j (by omega)
    have d1 := sf_deriv_aux p _ hsf Parisi.Spatial.System.original B b s hs
      (n + 2 * j) (crJet p n b s F j) hn2 hU θ hθ
    have d2 := sf_deriv_aux p _ hsf Parisi.Spatial.System.auxiliary B b s hs
      (n + 2 * j) (crJet p n b s F j) hn2 hU θ hθ
    have hdiff := d1.sub d2
    unfold crPath
    convert hdiff using 1
    rw [crJet_succ_aux, along_const_mul_aux, along_const_mul_aux]

end Parisi.ComparisonRecursion.Proofs
