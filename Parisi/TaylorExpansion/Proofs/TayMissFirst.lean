module
public import Parisi.TaylorExpansion.Statements.Errors

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private theorem first_mono {d : Dim} {L : Side} {n q : ℕ} {F : Parisi.Spatial.Test d L}
    (h : n ≤ q) (hF : First n F) : First q F := by
  intro σ τ hst
  exact hF σ τ (fun i hi => hst i (lt_of_lt_of_le hi h))

private theorem first_swap {d : Dim} {L : Side} (q : ℕ) (x y : Torus d L)
    {F : Parisi.Spatial.Test d L} (hF : First q F) : First q (swapTest x y F) := by
  intro σ τ hst
  exact hF (fun i => σ i ∘ Equiv.swap x y) (fun i => τ i ∘ Equiv.swap x y)
    (fun i hi => by
      show σ i ∘ Equiv.swap x y = τ i ∘ Equiv.swap x y
      rw [hst i hi])

private theorem first_sum {d : Dim} {L : Side} {ι : Type} (q : ℕ) (S : Finset ι)
    (f : ι → Parisi.Spatial.Test d L) (h : ∀ j, First q (f j)) :
    First q (fun σ => ∑ j ∈ S, f j σ) := by
  intro σ τ hst
  exact Finset.sum_congr rfl (fun j _ => h j σ τ hst)

private theorem first_tayMiss {d : Dim} {L : Side} (B : Finset (Torus d L))
    (N : Node d L) (F P : Form d L) (b s x y : Torus d L) (q : ℕ)
    (hI : First q (interaction N F.value x y)) (hP : First q (fun σ => P.value σ y)) :
    First q (tayMiss B N F P b s x y) := by
  intro σ τ hst
  unfold tayMiss
  split_ifs with hc
  · have h1 : interaction N F.value x y σ = interaction N F.value x y τ := hI σ τ hst
    have h2 : P.value σ y = P.value τ y := hP σ τ hst
    have h3 : oneSwap b s y (interaction N F.value x y) σ
        = oneSwap b s y (interaction N F.value x y) τ :=
      first_swap q (y + b) (y + b + s) hI σ τ hst
    rw [h1, h2, h3]
  · rfl

public theorem TayMissFirst : Parisi.TayMissFirstStatement := by
  intro d L B N F P b s n q hnq hI hP
  have hI' : ∀ x y, First q (interaction N F.value x y) :=
    fun x y => first_mono hnq (hI x y)
  have hmiss : ∀ x y, First q (tayMiss B N F P b s x y) :=
    fun x y => first_tayMiss B N F P b s x y q (hI' x y) (hP y)
  constructor
  · intro x y
    exact hmiss x y
  · intro x
    exact first_sum q Finset.univ (fun y => tayMiss B N F P b s x y) (fun y => hmiss x y)

end Parisi.TaylorExpansion.Proofs
