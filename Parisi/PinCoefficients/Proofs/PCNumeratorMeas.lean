module
public import Parisi.PinCoefficients.Statements.Basic

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

private lemma measurable_ite_const {Ω : Type*} [MeasurableSpace Ω] (P : Prop) [Decidable P]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => if P then f ω else g ω) := by
  by_cases h : P
  · simpa [h] using hf
  · simpa [h] using hg

private lemma measurable_pin_coord {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) (c : Parisi.Features (Parisi.Torus d L)) :
    Measurable (fun e : Parisi.Spatial.Env d L =>
      match c with
      | Sum.inl x => if x ∈ B then (0 : ℝ) else e.1 c
      | Sum.inr _ => e.1 c) := by
  rcases c with x | k
  · show Measurable (fun e : Parisi.Spatial.Env d L =>
      if x ∈ B then (0 : ℝ) else e.1 (Sum.inl x))
    exact measurable_ite_const _ measurable_const
      ((measurable_pi_apply (Sum.inl x)).comp measurable_fst)
  · show Measurable (fun e : Parisi.Spatial.Env d L => e.1 (Sum.inr k))
    exact (measurable_pi_apply (Sum.inr k)).comp measurable_fst

private lemma measurable_zeroPin {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) :
    Measurable (fun e : Parisi.Spatial.Env d L =>
      ((fun c : Parisi.Features (Parisi.Torus d L) =>
          match c with
          | Sum.inl x => if x ∈ B then (0 : ℝ) else e.1 c
          | Sum.inr _ => e.1 c), e.2)) :=
  Measurable.prodMk (Measurable.of_eval fun c => measurable_pin_coord B c) measurable_snd

public theorem PCNumeratorMeas : Parisi.PCNumeratorMeasStatement := by
  unfold Parisi.PCNumeratorMeasStatement
  intro hH p d L B i F A
  dsimp only [Parisi.Spatial.numerator]

  have hHσ : ∀ σ : Parisi.Spin (Parisi.Torus d L),
      Measurable (fun e : Parisi.Spatial.Env d L =>
        (Parisi.Spatial.auxSpin p (Parisi.torusK d L) (Parisi.Spatial.amp d L i B)).hamiltonian
          ((fun c : Parisi.Features (Parisi.Torus d L) =>
              match c with
              | Sum.inl x => if x ∈ B then (0 : ℝ) else e.1 c
              | Sum.inr _ => e.1 c), e.2) σ) :=
    fun σ => (hH p d L (Parisi.Spatial.amp d L i B) σ).comp (measurable_zeroPin B)
  refine Measurable.div ?_ ?_
  · refine Finset.measurable_sum _ fun σ _ => ?_
    exact measurable_ite_const _ (measurable_const.mul (hHσ σ).exp) measurable_const
  · refine Finset.measurable_sum _ fun σ _ => ?_
    exact measurable_ite_const _ (hHσ σ).exp measurable_const

end Parisi.PinCoefficients.Proofs
