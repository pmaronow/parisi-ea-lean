module
public import Parisi.ExchangeScore.Statements.Endpoint

namespace Parisi.ExchangeScore.Proofs

private def tupleSwap {d : Dim} {L : Side} {n : ℕ} (π : Equiv.Perm (Torus d L)) :
    (Fin n → Spin (Torus d L)) ≃ (Fin n → Spin (Torus d L)) :=
  Equiv.piCongrRight fun _ => Equiv.arrowCongr π.symm (Equiv.refl Bool)

private theorem tupleSwap_apply {d : Dim} {L : Side} {n : ℕ} (π : Equiv.Perm (Torus d L))
    (c : Fin n → Spin (Torus d L)) (a : Fin n) :
    tupleSwap π c a = fun z => c a (π z) := rfl

private theorem swapTest_extend {d : Dim} {L : Side} {n : ℕ} (x y : Torus d L)
    (U : Spatial.Test d L) (c : Fin n → Spin (Torus d L)) :
    Spatial.swapTest x y U (xsExtend c) =
      U (xsExtend (fun a => fun z => c a (Equiv.swap x y z))) := by
  unfold Spatial.swapTest
  congr 1
  funext i
  by_cases h : i < n <;> simp [xsExtend, h, Function.comp_def]

private theorem first_swapTest {d : Dim} {L : Side} {n : ℕ} (x y : Torus d L)
    {U : Spatial.Test d L} (hU : Spatial.First n U) :
    Spatial.First n (Spatial.swapTest x y U) := by
  unfold Spatial.First Spatial.swapTest
  intro σ τ hστ
  exact hU (fun i => σ i ∘ Equiv.swap x y) (fun i => τ i ∘ Equiv.swap x y)
    (fun i hi => congrArg (fun w => w ∘ Equiv.swap x y) (hστ i hi))

private theorem swap_twice {d : Dim} {L : Side} {n : ℕ} (x y : Torus d L)
    (c : Fin n → Spin (Torus d L)) :
    (fun a => fun z => (tupleSwap (Equiv.swap x y) c a) (Equiv.swap x y z)) = c := by
  funext a z
  show c a (Equiv.swap x y (Equiv.swap x y z)) = c a z
  rw [Equiv.swap_apply_self]

public theorem XsTupleSwap : Parisi.XsTupleSwapStatement := by
  intro d L B hF x y H' H hQ n U hU
  have hL := hF H' n U hU
  have hR := hF H n (Spatial.swapTest x y U) (first_swapTest x y hU)
  rw [hL, hR]
  refine Fintype.sum_equiv (tupleSwap (Equiv.swap x y)) _ _ ?_
  intro c
  have hprod : ∏ a, xsQ B H' (c a) = ∏ a, xsQ B H (tupleSwap (Equiv.swap x y) c a) :=
    Finset.prod_congr rfl fun a _ => hQ (c a)
  rw [swapTest_extend, swap_twice, hprod]

end Parisi.ExchangeScore.Proofs
