module
public import Parisi.AuxLevel.Statements.Spatial

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem sum_comm_mixture {ι κ : Type} [Fintype ι] [Fintype κ] (w : κ → ℝ) (f : κ → ι → ℝ) :
    ∑ q, w q * ∑ x, f q x = ∑ x, ∑ q, w q * f q x := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private theorem sum_const_eq_card (d : Dim) (L : Side) (c : ℝ) :
    ∑ _x : Torus d L, c = alN d L * c := by
  unfold alN
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

public theorem ALSpaceSum : Parisi.ALSpaceSumStatement := by
  intro p d L hmix hsite
  obtain ⟨w, _, hw⟩ := hmix

  have key : ∀ x : Torus d L,
      expect p .auxiliary ∅ (fun σ => gradHi d L σ x ^ 2) =
        ∑ q, w q * (alHigh (unit d L) (alPair q) x) ^ 2 := fun x =>
    hw (fun q => (alHigh (unit d L) (alPair q) x) ^ 2)

  have hnorm : expect p .auxiliary ∅ (fun σ => sizeSq (gradHi d L σ)) =
      ∑ q, w q * sizeSq (alHigh (unit d L) (alPair q)) :=
    hw (fun q => sizeSq (alHigh (unit d L) (alPair q)))
  calc expect p .auxiliary ∅ (fun σ => sizeSq (gradHi d L σ))
      = ∑ q, w q * ∑ x, (alHigh (unit d L) (alPair q) x) ^ 2 := hnorm
    _ = ∑ x, ∑ q, w q * (alHigh (unit d L) (alPair q) x) ^ 2 :=
        sum_comm_mixture w (fun q x => (alHigh (unit d L) (alPair q) x) ^ 2)
    _ = ∑ x, expect p .auxiliary ∅ (fun σ => gradHi d L σ x ^ 2) :=
        Finset.sum_congr rfl (fun x _ => (key x).symm)
    _ = ∑ _x : Torus d L, g p d L .auxiliary :=
        Finset.sum_congr rfl (fun x _ => hsite x)
    _ = alN d L * g p d L .auxiliary := sum_const_eq_card d L _

end Parisi.AuxLevel.Proofs
