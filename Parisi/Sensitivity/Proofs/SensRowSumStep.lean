module
public import Parisi.Sensitivity.Statements.Row

namespace Parisi.Sensitivity.Proofs

private theorem sensRowSwap {V : Type} [Fintype V] (K : Parisi.Profile V)
    (hK : Parisi.ValidProfile K) (Q : V → ℝ) :
    ∑ i, ∑ j, K i j * Q j = ∑ i, Parisi.Local.row K i * Q i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : ∑ i, K i j = Parisi.Local.row K j := by
    unfold Parisi.Local.row
    exact Finset.sum_congr rfl fun i _ => hK.1 i j
  rw [← Finset.sum_mul, hcol]

public theorem SensRowSumStep : Parisi.SensRowSumStepStatement := by
  unfold Parisi.SensRowSumStepStatement
  intro hRep hReal p V _ _ K hK
  unfold Parisi.SensReplicaSumStatement at hRep
  unfold Parisi.SensRealizedStatement at hReal
  have hL : ∀ i, Parisi.average (Parisi.profileEnsemble p K) (fun σ => Parisi.weighted (K i) σ 0 1) =
      ∑ j, K i j * ∫ G, Parisi.sensLawSq (Sum.inl j) G ∂(Parisi.profileEnsemble p K).toMeasure :=
    fun i => hRep V (Parisi.profileEnsemble p K) (K i)
  have hR : ∀ i, Parisi.Local.row K i * Parisi.sensQ (Parisi.amplitudes p K) (Sum.inl i) =
      Parisi.Local.row K i * ∫ G, Parisi.sensLawSq (Sum.inl i) G ∂(Parisi.profileEnsemble p K).toMeasure :=
    fun i => by rw [hReal p V K (Sum.inl i)]
  have key : ∑ i, Parisi.average (Parisi.profileEnsemble p K) (fun σ => Parisi.weighted (K i) σ 0 1) =
      ∑ i, Parisi.Local.row K i * Parisi.sensQ (Parisi.amplitudes p K) (Sum.inl i) := by
    rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_congr rfl (fun i _ => hR i)]
    exact sensRowSwap K hK _
  unfold Parisi.mean
  rw [key]

end Parisi.Sensitivity.Proofs
