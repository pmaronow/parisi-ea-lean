module
public import Parisi.Gauge.Statements.Measures
public import Parisi.Vendor.Spin.SpinGlassOrder.ReplicaSignChange

namespace Parisi.Gauge.Proofs

open MeasureTheory

private theorem gaugeOdd_score_eq (V : Type) [Fintype V] [DecidableEq V]
    (a : Parisi.Noise V) (τ : Parisi.Spin V) (e : Parisi.Edge V)
    (hmon : ∀ (σ : Parisi.Spin V) (j : Parisi.Features V),
      SpinGlass.spinMonomial (Parisi.gaugeSites V) j σ = Parisi.feature σ j)
    (hsign : Parisi.edgeSign τ e = -1) (g : Parisi.Features V → ℝ) :
    (∑ i ∈ Finset.univ.filter
        (fun i => SpinGlass.spinMonomial (Parisi.gaugeSites V) i τ = -1),
      (if i = Sum.inr e then Parisi.gaugeParity a (Sum.inr e) else 0) * g i) =
      Parisi.gaugeParity a (Sum.inr e) * g (Sum.inr e) := by
  have hmem : Sum.inr e ∈ Finset.univ.filter
      (fun i => SpinGlass.spinMonomial (Parisi.gaugeSites V) i τ = -1) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hmon τ (Sum.inr e)]
    exact hsign
  rw [Finset.sum_eq_single_of_mem (Sum.inr e) hmem]
  · simp
  · intro b _ hb
    simp [hb]

private theorem gaugeOdd_portTest_eq (V : Type) [Fintype V] [DecidableEq V]
    (a : Parisi.Noise V) (τ : Parisi.Spin V) (e : Parisi.Edge V)
    (hmon : ∀ (σ : Parisi.Spin V) (j : Parisi.Features V),
      SpinGlass.spinMonomial (Parisi.gaugeSites V) j σ = Parisi.feature σ j)
    (hsign : Parisi.edgeSign τ e = -1) (g : Parisi.Features V → ℝ) :
    Parisi.gaugePortTest a τ (fun z => z (Sum.inr e)) g =
      SpinGlass.twoReplicaPosteriorWeight (Parisi.gaugeSites V) (Parisi.gaugeSquares a) g τ *
        (∑ i ∈ Finset.univ.filter
            (fun i => SpinGlass.spinMonomial (Parisi.gaugeSites V) i τ = -1),
          (if i = Sum.inr e then Parisi.gaugeParity a (Sum.inr e) else 0) * g i) := by
  rw [gaugeOdd_score_eq V a τ e hmon hsign g]
  rfl

public theorem GaugeOdd : Parisi.GaugeOddStatement := by
  unfold Parisi.GaugeOddStatement
  intro V _ _ a hchar htrans τ e hsign _
  obtain ⟨hmon, _⟩ := hchar
  have key : (∫ z, Parisi.gaugeLikelihood a (some τ) z * z (Sum.inr e)
        ∂(Parisi.iid (Parisi.Features V)).toMeasure) =
      ∫ g, Parisi.gaugePortTest a τ (fun z => z (Sum.inr e)) g
        ∂SpinGlass.standardGaussianVector (Parisi.Features V) :=
    (htrans τ (fun z => z (Sum.inr e))).2.1
  rw [key]
  have hlem := SpinGlass.twoReplicaPosterior_oddLinear_integral_eq_zero (Parisi.gaugeSites V)
    (Parisi.gaugeSquares a)
    (fun i => if i = Sum.inr e then Parisi.gaugeParity a (Sum.inr e) else 0) τ
  exact (integral_congr_ae (ae_of_all _ (gaugeOdd_portTest_eq V a τ e hmon hsign))).trans hlem

end Parisi.Gauge.Proofs
