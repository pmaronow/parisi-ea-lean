module
public import Parisi.AuxPath.Statements.IPKernel

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory Parisi.AuxPath.IP Parisi.Spatial

private lemma good_transfer {X A Y : Type} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace Y] (b : Y → ℝ) (hb : Measurable b) (hpos : ∀ y, 0 < b y)
    (μ : Measure X) (φ : X → Y) (κ : Measure A) [IsProbabilityMeasure κ]
    (ψ : A → Y) (hψ : Measurable ψ) (hcoup : μ.map φ = κ.map ψ)
    (hgood : Integrable (fun x => b (φ x)) μ ∧ 0 < ∫ x, b (φ x) ∂μ) :
    Integrable (fun a => b (ψ a)) κ ∧ 0 < ∫ a, b (ψ a) ∂κ := by
  have hmeasI : Integrable b (κ.map ψ) ↔ Integrable (fun a => b (ψ a)) κ :=
    integrable_map_measure hb.aestronglyMeasurable hψ.aemeasurable
  have hintegral : ∫ y, b y ∂(κ.map ψ) = ∫ a, b (ψ a) ∂κ :=
    integral_map hψ.aemeasurable hb.aestronglyMeasurable
  by_cases hφ : AEMeasurable φ μ
  · have hI : Integrable b (μ.map φ) ↔ Integrable (fun x => b (φ x)) μ :=
      integrable_map_measure hb.aestronglyMeasurable hφ
    have hV : ∫ y, b y ∂(μ.map φ) = ∫ x, b (φ x) ∂μ :=
      integral_map hφ hb.aestronglyMeasurable
    rw [hcoup] at hI hV
    refine ⟨hmeasI.1 (hI.2 hgood.1), ?_⟩
    rw [← hintegral, hV]
    exact hgood.2
  · have hne : μ.map φ ≠ 0 := by
      rw [hcoup]
      exact IsProbabilityMeasure.ne_zero _
    have hμ0 : μ ≠ 0 := fun h => hne (by rw [h, Measure.map_zero])
    obtain ⟨c, hc⟩ : ∃ c : Y, μ.map φ = Measure.dirac c :=
      ⟨_, Measure.map_of_not_aemeasurable_of_ne_zero hφ hμ0⟩
    have hdir : κ.map ψ = Measure.dirac c := hcoup.symm.trans hc
    have hI : Integrable b (κ.map ψ) := by
      rw [hdir]
      exact integrable_dirac' hb.stronglyMeasurable enorm_lt_top
    refine ⟨hmeasI.1 hI, ?_⟩
    rw [← hintegral, hdir, integral_dirac' b c hb.stronglyMeasurable]
    exact hpos c

private lemma measurableSet_good {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (k : Ω → Measure A) (hk : Measurable k) (hprob : ∀ p, IsProbabilityMeasure (k p))
    (F : Ω → A → ℝ) (hF : Measurable (Function.uncurry F)) :
    MeasurableSet {p | Integrable (F p) (k p) ∧ 0 < ∫ a, F p a ∂(k p)} := by
  let κ : ProbabilityTheory.Kernel Ω A := ⟨k, hk⟩
  have hκ : ProbabilityTheory.IsMarkovKernel κ := ⟨hprob⟩
  have hS : StronglyMeasurable (Function.uncurry F) := hF.stronglyMeasurable
  have h1 : MeasurableSet {p | Integrable (F p) (κ p)} :=
    ProbabilityTheory.measurableSet_kernel_integrable hS
  have h2 : Measurable (fun p => ∫ a, F p a ∂(κ p)) :=
    (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right (κ := κ) hS).measurable
  have h3 : MeasurableSet {p | 0 < ∫ a, F p a ∂(κ p)} := measurableSet_lt measurable_const h2
  exact h1.inter h3

private lemma base_pos {d : Dim} {L : Side} (H : Energy d L) (s : ℝ)
    (z : Parisi.Spatial.Path d L) : 0 < base H s z := by
  unfold base Parisi.partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩

public theorem auxPathIPRegular : Parisi.auxPathIPRegularStatement := by
  unfold Parisi.auxPathIPRegularStatement
  intro hBase hAux d L Ω A _ _ P k z hm H s hbase
  unfold Parisi.auxPathIPBaseStatement at hBase
  unfold Parisi.AuxPath.IP.matched at hm
  obtain ⟨_, hkprob, hkmeas, hzmeas, _, _, R, f, g, hf, hg, hcoup⟩ := hm

  have hT : ∀ᵐ τ ∂(treeLaw d L), Integrable (fun a => base H s (treeZ τ a)) (treeK τ) ∧
      0 < ∫ a, base H s (treeZ τ a) ∂(treeK τ) := hBase hAux d L H s
  have hfT : ∀ᵐ w ∂R, Integrable (fun a => base H s (treeZ (f w) a)) (treeK (f w)) ∧
      0 < ∫ a, base H s (treeZ (f w) a) ∂(treeK (f w)) :=
    hf.quasiMeasurePreserving.tendsto_ae.eventually hT

  have hR : ∀ᵐ w ∂R, Integrable (fun a => base H s (z (g w) a)) (k (g w)) ∧
      0 < ∫ a, base H s (z (g w) a) ∂(k (g w)) := by
    filter_upwards [hfT, hcoup] with w hw1 hw2
    have := hkprob (g w)
    exact good_transfer (base H s) hbase (base_pos H s) (treeK (f w)) (treeZ (f w))
      (k (g w)) (z (g w)) (hzmeas.of_uncurry_left) hw2 hw1

  have hmeas : MeasurableSet {p | Integrable (fun a => base H s (z p a)) (k p) ∧
      0 < ∫ a, base H s (z p a) ∂(k p)} :=
    measurableSet_good k hkmeas hkprob (fun p a => base H s (z p a)) (hbase.comp hzmeas)
  have hP : ∀ᵐ p ∂P, Integrable (fun a => base H s (z p a)) (k p) ∧
      0 < ∫ a, base H s (z p a) ∂(k p) := by
    have h := (ae_map_iff hg.measurable.aemeasurable hmeas).2 hR
    rw [hg.map_eq] at h
    exact h
  unfold Parisi.AuxPath.IP.regular
  exact hP

end Parisi.AuxPath.Proofs
