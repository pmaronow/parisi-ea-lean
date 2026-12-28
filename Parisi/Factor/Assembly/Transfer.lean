module
public import Parisi.Factor.Statements.Transfer

@[expose] public section
open MeasureTheory
namespace Parisi
open Local

theorem faTermEq_of_gauge (gauge : faFieldGaugeStatement) : faTermEqStatement := by
  intro V _ _ p K n F φ i ω
  obtain ⟨hs, hb⟩ := gauge V p K (ω.2 0) ω.1 i
  unfold faTerm factorTerm faValue faField faX
  rw [hs, hb]

theorem faTermL1_of_product (eqn : faTermEqStatement) (prod : faProductStatement)
    (fixed : faFixedFieldStatement) : faTermL1Statement := by
  intro V _ _ p K n F φ Q P hj hs hw i
  have ht := eqn V p K n F φ i
  constructor
  · have hint := hj.2.2.1.integrable_comp_of_integrable (hw i).2.1
    rw [funext ht]
    exact prod _ _ Q Prod.snd _ _ _ measurable_snd (hs i).1 hint
  · intro z
    have hint := fixed V ((profileKernel p K).realized z)
      (fun σ => faField p K φ (gaugeNoise σ z) i) ((hw i).2.2 z)
    have he : factorTerm p K i F φ z = fun σ =>
        (↑(faValue K F i σ - fullMean p K i F) : ℂ) * faField p K φ (gaugeNoise (σ 0) z) i :=
      funext fun σ => ht (z, σ)
    rw [he]
    exact prod _ _ _ id _ _ _ measurable_id (hs i).1 hint

theorem faTransfer_of_fubini (terms : faTermL1Statement) (integrate : faFubiniStatement) :
    faTransferStatement := by
  intro V _ _ p K n F φ Q P hj hs hw i
  obtain ⟨ht, hz⟩ := terms V p K n F φ Q P hj hs hw i
  obtain ⟨hi, he⟩ := integrate V p K n F φ Q i hj.1 ht hz
  exact ⟨hi, ht, he⟩

theorem faProjection_of_transfer (eqn : faTermEqStatement) (cov : faProjectCovStatement) :
    faProjectionStatement := by
  intro V _ _ p K n F φ Q P π M hπ hφ hs hw ht
  refine ⟨?_, ?_, fun i => cov V p K n F φ Q π i hs ht (eqn V p K n F φ i)⟩
  · intro a b c d
    unfold faProject
    rw [← map_sub, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hπ _) 2).trans (hφ a b c d)
  · intro i
    exact ⟨π.continuous.measurable.comp (hw i).1, π.integrable_comp (hw i).2.1⟩

end Parisi
