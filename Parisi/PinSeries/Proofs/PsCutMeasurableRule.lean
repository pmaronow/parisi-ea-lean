module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open MeasureTheory

private lemma measurable_lin_comp {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (c : I → ℝ) (z : Ω → I → ℝ) (hz : ∀ i, Measurable fun ω => z ω i) :
    Measurable fun ω => Parisi.Local.lin c (z ω) := by
  unfold Parisi.Local.lin
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hz i)

private lemma measurable_psZ_comp {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    (A : J → I → ℝ) (w : Ω → J → ℝ) (z : Ω → I → ℝ)
    (hw : ∀ j, Measurable fun ω => w ω j) (hz : ∀ i, Measurable fun ω => z ω i) :
    Measurable fun ω => Parisi.psZ A (w ω) (z ω) := by
  unfold Parisi.psZ
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (hw j).mul (Real.continuous_exp.measurable.comp (measurable_lin_comp (A j) z hz))

private lemma measurable_psH_comp {Ω I J : Type} {d : Dim} {L : Side}
    [MeasurableSpace Ω] [Fintype I] [Fintype J]
    (A : Parisi.PsRows d L I J) (w : Ω → J → ℝ) (z : Ω → I → ℝ)
    (hw : ∀ j, Measurable fun ω => w ω j) (hz : ∀ i, Measurable fun ω => z ω i) :
    ∀ σ : Parisi.PsSpin d L, Measurable fun ω => Parisi.psH A (w ω) (z ω) σ := by
  intro σ
  unfold Parisi.psH
  exact Real.measurable_log.comp (measurable_psZ_comp (fun l => A (σ, l)) w z hw hz)

public theorem PsCutMeasurableRule : Parisi.PsCutMeasurableRuleStatement := by
  unfold Parisi.PsCutMeasurableRuleStatement
  intro hs hw
  unfold Parisi.Contracts.SpinKernelStatement at hs
  unfold Parisi.PsWeightMeasurableStatement at hw
  unfold Parisi.PsCutMeasurableStatement
  obtain ⟨-, hk, -, -⟩ := hs
  intro p d L r Kp i B
  let Ω := Parisi.Law (Parisi.Spatial.Leaves d) × (Parisi.PsCoord d L r → ℝ)
  have hH := measurable_psH_comp (Ω := Ω) (Parisi.psRows p Kp i r)
    (fun a : Ω => Parisi.psWeight r a.1) (fun a : Ω => a.2)
    (fun l => (hw d r l).comp measurable_fst)
    (fun c => (measurable_pi_apply c).comp measurable_snd)
  obtain ⟨hreal, hcond⟩ := hk (Parisi.Torus d L) Ω
    (⟨fun (a : Ω) σ => Parisi.psH (Parisi.psRows p Kp i r) (Parisi.psWeight r a.1) a.2 σ⟩ :
      Parisi.SpinKernel (Parisi.Torus d L) Ω) hH
  exact ⟨hreal, hcond B⟩

end Parisi.PinSeries.Proofs
