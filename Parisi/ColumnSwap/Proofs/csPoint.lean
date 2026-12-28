module
public import Parisi.ColumnSwap.Statements.Exchange

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial Parisi.ColumnSwap

private lemma turn_val {d : Dim} {L : Side} (N : Node d L) (b s y : Torus d L)
    (σ : Config d L) (hA : antisymmetric N.input b s) :
    N.input.value (turn b s y σ) y = -N.input.value σ y :=
  hA y σ

private lemma exch_term {d : Dim} {L : Side} (N : Node d L) (F : Field d L)
    (b s y x : Torus d L) (σ : Config d L) (hA : antisymmetric N.input b s) :
    exchRow N F b s y σ x =
      F σ x * matrix N.chain σ false x y * N.input.value σ y
        + F (turn b s y σ) x * column N.chain b s σ x y * N.input.value σ y := by
  have h1 : oneSwap b s y (interaction N F x y) σ
      = F (turn b s y σ) x * matrix N.chain (turn b s y σ) false x y
          * N.input.value (turn b s y σ) y := rfl
  have h2 : exchRow N F b s y σ x
      = interaction N F x y σ - oneSwap b s y (interaction N F x y) σ := rfl
  have h3 : interaction N F x y σ = F σ x * matrix N.chain σ false x y * N.input.value σ y :=
    rfl
  have h4 : column N.chain b s σ x y = matrix N.chain (turn b s y σ) false x y := rfl
  rw [h2, h1, h3, turn_val N b s y σ hA, h4]
  ring

public theorem csPoint : Parisi.csPointStatement := by
  unfold Parisi.csPointStatement
  intro d L N l F b s hA σ x
  have hsum : ∑ y, exchRow N F b s y σ x
      = F σ x * ∑ y, matrix N.chain σ false x y * N.input.value σ y
        + ∑ y, F (turn b s y σ) x * column N.chain b s σ x y * N.input.value σ y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [exch_term N F b s y x σ hA]
    ring
  have hdelta : ∑ y, (F σ x - F (turn b s y σ) x) * column N.chain b s σ x y
        * N.input.value σ y
      = F σ x * ∑ y, column N.chain b s σ x y * N.input.value σ y
        - ∑ y, F (turn b s y σ) x * column N.chain b s σ x y * N.input.value σ y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hM : ∑ y, (matrix N.chain σ false x y - column N.chain b s σ x y)
        * N.input.value σ y
      = ∑ y, matrix N.chain σ false x y * N.input.value σ y
        - ∑ y, column N.chain b s σ x y * N.input.value σ y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  show 2 * (F σ x * ∑ y, matrix N.chain σ false x y * N.input.value σ y)
      - (∑ y, exchRow N F b s y σ x) - F σ x * combine l σ x
      = (∑ y, (F σ x - F (turn b s y σ) x) * column N.chain b s σ x y
          * N.input.value σ y)
        + F σ x * ((∑ y, (matrix N.chain σ false x y - column N.chain b s σ x y)
          * N.input.value σ y) - combine l σ x)
  rw [hsum, hdelta, hM]
  ring

end Parisi.ColumnSwap.Proofs
