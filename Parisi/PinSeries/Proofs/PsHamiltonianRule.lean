module
public import Parisi.PinSeries.Statements.Limit

namespace Parisi.PinSeries.Proofs

open Parisi Parisi.Spatial MeasureTheory Filter Topology

private theorem ps_pointwise {d : Dim} {L : Side} (p : Parameters) (K : Mat d L) (i : System)
    (norm : PsNormalizeStatement) (exhaust : PsExhaustStatement)
    (dot : PsRowDotStatement) (mark : PsMarkDotStatement)
    (ω : Env d L) (σ : PsSpin d L)
    (hint : Integrable (fun α : Leaves d => Real.exp (twist (amp d L i ∅) (leafField ω.2 α) σ))
      ω.2.1.toMeasure)
    (hpos : 0 < extra (amp d L i ∅) ω.2 σ) :
    Tendsto (fun r => psH (psRows p K i r) (psWeight r ω.2.1) (psDraw r ω) σ) atTop
      (𝓝 (profileEnergy p K ω.1 σ + Real.log (extra (amp d L i ∅) ω.2 σ))) := by
  have hS : Tendsto (fun r : ℕ => ∑ α : PsLeaf d r, psWeight r ω.2.1 α *
      Real.exp (twist (amp d L i ∅) (leafField ω.2 α.val) σ)) atTop
      (𝓝 (extra (amp d L i ∅) ω.2 σ)) :=
    norm exhaust d ω.2.1 (fun α : Leaves d => Real.exp (twist (amp d L i ∅) (leafField ω.2 α) σ))
      hint
  have hZ : ∀ r : ℕ, psH (psRows p K i r) (psWeight r ω.2.1) (psDraw r ω) σ =
      Real.log (Real.exp (profileEnergy p K ω.1 σ) *
        ∑ α : PsLeaf d r, psWeight r ω.2.1 α *
          Real.exp (twist (amp d L i ∅) (leafField ω.2 α.val) σ)) := by
    intro r
    dsimp only [psH, psZ]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [dot mark p d L r K i ω σ α, Real.exp_add]
    ring
  have hlim : Tendsto (fun r : ℕ => Real.exp (profileEnergy p K ω.1 σ) *
      ∑ α : PsLeaf d r, psWeight r ω.2.1 α *
        Real.exp (twist (amp d L i ∅) (leafField ω.2 α.val) σ)) atTop
      (𝓝 (Real.exp (profileEnergy p K ω.1 σ) * extra (amp d L i ∅) ω.2 σ)) :=
    Filter.Tendsto.const_mul (Real.exp (profileEnergy p K ω.1 σ)) hS
  have hne : Real.exp (profileEnergy p K ω.1 σ) * extra (amp d L i ∅) ω.2 σ ≠ 0 :=
    (mul_pos (Real.exp_pos _) hpos).ne'
  have hlog := hlim.log hne
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at hlog
  exact Filter.Tendsto.congr (fun r => (hZ r).symm) hlog

public theorem PsHamiltonianRule : Parisi.PsHamiltonianRuleStatement := by
  intro aux exhaust norm mark dot p d L K i
  have : IsProbabilityMeasure (treeLaw d L) := by
    unfold treeLaw Cascade.markedLaw
    infer_instance
  have : IsProbabilityMeasure (ambient d L) := by
    unfold ambient
    infer_instance
  have hq : Measure.QuasiMeasurePreserving (Prod.snd : Env d L → Tree d L) (ambient d L)
      (treeLaw d L) := by
    unfold ambient
    exact Measure.quasiMeasurePreserving_snd
  filter_upwards [hq.ae ((aux p d L).2.2.2.2.1 (amp d L i ∅))] with ω hω σ
  exact ps_pointwise p K i norm exhaust dot mark ω σ (hω σ).1 (hω σ).2

end Parisi.PinSeries.Proofs
