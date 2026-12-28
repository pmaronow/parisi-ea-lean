module
public import Parisi.PinSeries.Statements.Limit

open MeasureTheory Filter Topology

namespace Parisi.PinSeries.Proofs

private lemma psEval_nonneg {d : Parisi.Dim} {L : Parisi.Side} (G : Parisi.PsLaw d L)
    (U : Parisi.Spatial.Test d L) (hU : ∀ σ, 0 ≤ U σ) : 0 ≤ Parisi.psEval G U := by
  unfold Parisi.psEval
  exact integral_nonneg fun σ => hU σ

private lemma psRead_nonneg {d : Parisi.Dim} {L : Parisi.Side} (B : Finset (Parisi.Torus d L))
    (q : ℝ) (U : Parisi.Spatial.Test d L) (hU : ∀ σ, 0 ≤ U σ) (G : Parisi.PsLaw d L) :
    0 ≤ Parisi.psRead B q U G := by
  unfold Parisi.psRead
  exact mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (psEval_nonneg G U hU)

private lemma psRead_tendsto {d : Parisi.Dim} {L : Parisi.Side} (B : Finset (Parisi.Torus d L))
    (q : ℝ) (U : Parisi.Spatial.Test d L) (G : ℕ → Parisi.PsLaw d L) (H : Parisi.PsLaw d L)
    (hpos : 0 < H.toMeasure.real (Parisi.pinEvent B))
    (hm : Tendsto (fun r => (G r).toMeasure.real (Parisi.pinEvent B)) atTop
      (𝓝 (H.toMeasure.real (Parisi.pinEvent B))))
    (he : Tendsto (fun r => Parisi.psEval (G r) U) atTop (𝓝 (Parisi.psEval H U))) :
    Tendsto (fun r => Parisi.psRead B q U (G r)) atTop (𝓝 (Parisi.psRead B q U H)) := by
  unfold Parisi.psRead
  exact (hm.rpow_const (Or.inl hpos.ne')).mul he

private lemma psBounds_of_parts {X : Type} [MeasurableSpace X] (μ : Measure X)
    {d : Parisi.Dim} {L : Parisi.Side} (H : X → Parisi.PsLaw d L) (C : ℝ)
    (B : Finset (Parisi.Torus d L)) (n : ℕ) (U : Parisi.Spatial.Test d L)
    (h1 : Integrable (fun x => Parisi.psEval (H x) U) μ)
    (h2 : Integrable (fun x => Parisi.psEval (Parisi.pinned (H x) B) U) μ)
    (h3 : ∀ q : ℝ, 0 ≤ q → Integrable (fun x => Parisi.psRead B q U (H x)) μ ∧
      (∫ x, Parisi.psRead B q U (H x) ∂μ) ≤
        Parisi.Spatial.pinCost C B.card n q * ∫ x, Parisi.psEval (H x) U ∂μ)
    (h4 : Parisi.Spatial.eligible n U B →
      (Parisi.Spatial.pinCost C B.card n 0)⁻¹ * (∫ x, Parisi.psEval (H x) U ∂μ) ≤
          ∫ x, Parisi.psEval (Parisi.pinned (H x) B) U ∂μ ∧
        (∫ x, Parisi.psEval (Parisi.pinned (H x) B) U ∂μ) ≤
          Parisi.Spatial.pinCost C B.card n 0 * ∫ x, Parisi.psEval (H x) U ∂μ) :
    Parisi.psBounds μ H C B n U :=
  And.intro h1 (And.intro h2 (And.intro h3 h4))

public theorem PsPassRule : Parisi.PsPassRuleStatement := by
  unfold Parisi.PsPassRuleStatement Parisi.PsPassStatement
  intro hTest hTuple hCond hEval hFatou hMean X mX μ hμ d L G H C B n U hFirst hU hpos hatom hb

  have hM : ∀ᵐ x ∂μ, Tendsto (fun r => (G r x).toMeasure.real (Parisi.pinEvent B)) atTop
      (𝓝 ((H x).toMeasure.real (Parisi.pinEvent B))) := by
    filter_upwards [hatom] with x hx
    exact (hCond d L (fun r => G r x) (H x) B hx (hpos x)).1
  have hE : ∀ᵐ x ∂μ, Tendsto (fun r => Parisi.psEval (G r x) U) atTop
      (𝓝 (Parisi.psEval (H x) U)) := by
    filter_upwards [hatom] with x hx
    exact hEval hTuple d L (fun r => G r x) (H x) hx n U hFirst
  have hAtomPin : ∀ᵐ x ∂μ, Parisi.psAtomLimit (fun r => Parisi.pinned (G r x) B)
      (Parisi.pinned (H x) B) := by
    filter_upwards [hatom] with x hx
    exact (hCond d L (fun r => G r x) (H x) B hx (hpos x)).2

  have hU1 : ∀ r, Integrable (fun x => Parisi.psEval (G r x) U) μ := fun r => (hb r).1
  have hU2 : ∀ r, Integrable (fun x => Parisi.psEval (Parisi.pinned (G r x) B) U) μ :=
    fun r => (hb r).2.1
  obtain ⟨hIntH, hMU⟩ := hMean hTest hTuple hEval X μ d L G H n U hFirst hU1 hatom
  obtain ⟨hIntHB, hMB⟩ := hMean hTest hTuple hEval X μ d L
    (fun r x => Parisi.pinned (G r x) B) (fun x => Parisi.pinned (H x) B) n U hFirst hU2
    hAtomPin

  have hPart3 : ∀ q : ℝ, 0 ≤ q → Integrable (fun x => Parisi.psRead B q U (H x)) μ ∧
      (∫ x, Parisi.psRead B q U (H x) ∂μ) ≤
        Parisi.Spatial.pinCost C B.card n q * ∫ x, Parisi.psEval (H x) U ∂μ := by
    intro q hq
    have hconv : ∀ᵐ x ∂μ, Tendsto (fun r => Parisi.psRead B q U (G r x)) atTop
        (𝓝 (Parisi.psRead B q U (H x))) := by
      filter_upwards [hM, hE] with x hMx hEx
      exact psRead_tendsto B q U (fun r => G r x) (H x) (hpos x) hMx hEx
    have hbound : ∀ r, (∫ x, Parisi.psRead B q U (G r x) ∂μ) ≤
        (fun r => Parisi.Spatial.pinCost C B.card n q * ∫ x, Parisi.psEval (G r x) U ∂μ) r :=
      fun r => ((hb r).2.2.1 q hq).2
    have hlim : Tendsto (fun r => Parisi.Spatial.pinCost C B.card n q *
        ∫ x, Parisi.psEval (G r x) U ∂μ) atTop
        (𝓝 (Parisi.Spatial.pinCost C B.card n q * ∫ x, Parisi.psEval (H x) U ∂μ)) :=
      hMU.const_mul _
    exact hFatou X μ (fun r x => Parisi.psRead B q U (G r x))
      (fun x => Parisi.psRead B q U (H x))
      (fun r => Parisi.Spatial.pinCost C B.card n q * ∫ x, Parisi.psEval (G r x) U ∂μ)
      (Parisi.Spatial.pinCost C B.card n q * ∫ x, Parisi.psEval (H x) U ∂μ)
      (fun r => ((hb r).2.2.1 q hq).1)
      (fun r x => psRead_nonneg B q U hU (G r x))
      hconv hbound hlim

  have hPart4 : Parisi.Spatial.eligible n U B →
      (Parisi.Spatial.pinCost C B.card n 0)⁻¹ * (∫ x, Parisi.psEval (H x) U ∂μ) ≤
          ∫ x, Parisi.psEval (Parisi.pinned (H x) B) U ∂μ ∧
        (∫ x, Parisi.psEval (Parisi.pinned (H x) B) U ∂μ) ≤
          Parisi.Spatial.pinCost C B.card n 0 * ∫ x, Parisi.psEval (H x) U ∂μ := by
    intro hel
    have hlow : ∀ r, (Parisi.Spatial.pinCost C B.card n 0)⁻¹ *
        (∫ x, Parisi.psEval (G r x) U ∂μ) ≤
          ∫ x, Parisi.psEval (Parisi.pinned (G r x) B) U ∂μ :=
      fun r => ((hb r).2.2.2 hel).1
    have hup : ∀ r, (∫ x, Parisi.psEval (Parisi.pinned (G r x) B) U ∂μ) ≤
        Parisi.Spatial.pinCost C B.card n 0 * (∫ x, Parisi.psEval (G r x) U ∂μ) :=
      fun r => ((hb r).2.2.2 hel).2
    have hLowLim : Tendsto (fun r => (Parisi.Spatial.pinCost C B.card n 0)⁻¹ *
        (∫ x, Parisi.psEval (G r x) U ∂μ)) atTop
        (𝓝 ((Parisi.Spatial.pinCost C B.card n 0)⁻¹ * (∫ x, Parisi.psEval (H x) U ∂μ))) :=
      hMU.const_mul _
    have hUpLim : Tendsto (fun r => Parisi.Spatial.pinCost C B.card n 0 *
        (∫ x, Parisi.psEval (G r x) U ∂μ)) atTop
        (𝓝 (Parisi.Spatial.pinCost C B.card n 0 * (∫ x, Parisi.psEval (H x) U ∂μ))) :=
      hMU.const_mul _
    exact ⟨le_of_tendsto_of_tendsto' hLowLim hMB hlow,
      le_of_tendsto_of_tendsto' hMB hUpLim hup⟩
  exact psBounds_of_parts μ H C B n U hIntH hIntHB hPart3 hPart4

end Parisi.PinSeries.Proofs
