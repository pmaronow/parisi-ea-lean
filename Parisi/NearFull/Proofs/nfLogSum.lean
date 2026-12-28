module
public import Parisi.NearFull.Statements.Transfer

namespace Parisi.NearFull.Proofs

open MeasureTheory

private theorem partition_pos_of_spinKernel {V : Type} [Fintype V] [DecidableEq V]
    (hK : Parisi.Contracts.SpinKernelStatement) (H : Parisi.Spin V → ℝ) :
    0 < Parisi.partition H := by
  unfold Parisi.Contracts.SpinKernelStatement at hK
  exact (hK.1 V H).1

private theorem nfLogZ_split_pointwise
    (hK : Parisi.Contracts.SpinKernelStatement)
    (p : Parisi.Parameters) {U W V : Type}
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (e : U ⊕ W ≃ V) (A : Parisi.Profile U) (B : Parisi.Profile V)
    (hsplit : ∀ z, Parisi.partition (Parisi.profileEnergy p B z) =
      Parisi.partition (Parisi.profileEnergy p A (Parisi.nfNoise (Parisi.nfLeft e) z)) *
      Parisi.partition (Parisi.profileEnergy p (0 : Parisi.Profile W)
        (Parisi.nfNoise (Parisi.nfRight e) z)))
    (z : Parisi.Noise V) :
    Parisi.nfLogZ p B z =
      Parisi.nfLogZ p A (Parisi.nfNoise (Parisi.nfLeft e) z) +
        Parisi.nfLogZ p (0 : Parisi.Profile W) (Parisi.nfNoise (Parisi.nfRight e) z) := by
  unfold Parisi.nfLogZ
  rw [hsplit z]
  exact Real.log_mul
    (partition_pos_of_spinKernel hK _).ne'
    (partition_pos_of_spinKernel hK _).ne'

public theorem nfLogSum : Parisi.nfLogSumStatement := by
  unfold Parisi.nfLogSumStatement
  intro hK p U W V _ _ _ _ _ _ e A B hsplit hintA hintB
  have hcongr : (fun z => Parisi.nfLogZ p B z) =ᵐ[(iid (Parisi.Features V)).toMeasure]
      (fun z => Parisi.nfLogZ p A (Parisi.nfNoise (Parisi.nfLeft e) z) +
        Parisi.nfLogZ p (0 : Parisi.Profile W) (Parisi.nfNoise (Parisi.nfRight e) z)) :=
    MeasureTheory.ae_of_all _ (nfLogZ_split_pointwise hK p e A B hsplit)
  rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_add hintA hintB]

end Parisi.NearFull.Proofs
