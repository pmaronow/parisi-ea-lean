module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma tayGConv_K_transl (hK : tayGKernel d L) (x y z : Torus d L) :
    torusK d L (x + z) (y + z) = torusK d L x y := by
  obtain ⟨-, -, hT, -, -⟩ := hK
  exact hT x y z

private lemma tayGConv_low_transl (hS : SpectrumFacts d L) (x y z : Torus d L) :
    Spatial.low d L (x + z) (y + z) = Spatial.low d L x y := by
  obtain ⟨-, -, -, -, hQP, -⟩ := hS
  obtain ⟨-, -, -, hT, -, -⟩ := hQP
  exact hT x y z

private lemma tayGConv_mul_transl (hK : tayGKernel d L) (hS : SpectrumFacts d L)
    (x y b : Torus d L) :
    Spatial.mul (torusK d L) (Spatial.low d L) (x + b) (y + b) =
      Spatial.mul (torusK d L) (Spatial.low d L) x y := by
  unfold Spatial.mul
  refine (Fintype.sum_equiv (Equiv.addRight b)
    (fun w => torusK d L x w * Spatial.low d L w y)
    (fun z => torusK d L (x + b) z * Spatial.low d L z (y + b)) ?_).symm
  intro w
  simp only [Equiv.coe_addRight]
  rw [tayGConv_K_transl hK, tayGConv_low_transl hS]

private lemma tayGConv_identity_transl (x y b : Torus d L) :
    Spatial.identity d L (x + b) (y + b) = Spatial.identity d L x y := by
  simp [Spatial.identity]

public theorem TayGConv : Parisi.TayGConvStatement := by
  unfold Parisi.TayGConvStatement Parisi.tayGConv
  intro d L hK hS s x y b
  simp only [Spatial.convolve, Bool.false_eq_true, ↓reduceIte]
  rw [tayGConv_mul_transl hK hS, tayGConv_identity_transl]

end Parisi.TaylorExpansion.Proofs
