module
public import Parisi.OddExpansion.Statements.High

namespace Parisi.OddExpansion.Proofs

open Parisi Parisi.Spatial

private lemma expect_nonneg_of_nonneg {d : Dim} {L : Side} {p : Parameters} {i : System}
    {B : Finset (Torus d L)} {F : Test d L} (hF : ∀ σ, 0 ≤ F σ) :
    0 ≤ expect p i B F := by
  unfold expect markedAverage
  exact MeasureTheory.integral_nonneg fun _ =>
    MeasureTheory.integral_nonneg fun σ => hF σ

private lemma mean_nonneg_of_nonneg {V : Type} [Fintype V] {a : V → ℝ}
    (h : ∀ x, 0 ≤ a x) : 0 ≤ mean a := by
  unfold mean
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

private lemma osc_term_nonneg {d : Dim} {L : Side} (p : Parameters) (i : System)
    (F : Field d L) (s : Torus d L) :
    0 ≤ mean (fun x => expect p i ∅ fun σ =>
      Real.sqrt (∑ y, (F σ x - swapTest y (y + s) (fun τ => F τ x) σ) ^ 2)) :=
  mean_nonneg_of_nonneg fun _ =>
    expect_nonneg_of_nonneg fun _ => Real.sqrt_nonneg _

public theorem oeOsc : Parisi.oeOscStatement := by
  unfold Parisi.oeOscStatement
  intro p d L _ i n F _
  unfold Parisi.Spatial.osc
  exact le_trans (osc_term_nonneg p i F 0)
    (Finset.le_sup' (fun s : Torus d L => mean (fun x => expect p i ∅ fun σ =>
      Real.sqrt (∑ y, (F σ x - swapTest y (y + s) (fun τ => F τ x) σ) ^ 2)))
      (Finset.mem_univ (0 : Torus d L)))

end Parisi.OddExpansion.Proofs
