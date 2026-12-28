module
public import Parisi.AuxKernel.Statements.Transport

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

theorem akEval_of_cylinder (hr : ReplicasStatement) (hc : AKCylinderStatement)
    (hb : AKEvalBoundStatement) : AKEvalStatement := by
  intro d L n F hF
  obtain ⟨hm, C, hC⟩ := hc d L n F hF
  obtain ⟨he, h⟩ := hb hr d L F C hm hC
  exact ⟨hm, he, fun G => (h G).1, C, fun G => (h G).2⟩

private theorem akIntegral_of_preserving {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    {g : Y → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable).symm

theorem akOriginal_of_zero (hs : SpinKernelStatement) (ht : TorusProfileStatement)
    (hz : AKZeroLawStatement) (he : AKEvalStatement) : AKOriginalStatement := by
  intro p d L n F hF
  exact akIntegral_of_preserving (hz hs ht p d L) (he d L n F hF).2.1

theorem akPhysical_of_columns (hc : AKColumnsStatement) : AKPhysicalEquivStatement := by
  intro p d L π hπ
  obtain ⟨e, hf, ha⟩ := hc _ π
  have hk (x y) : torusK d L (π x) (π y) = torusK d L x y := by
    simp only [torusK, hπ]
  refine ⟨e, fun z σ => ?_⟩
  unfold profileEnergy amplitudeEnergy
  apply Fintype.sum_equiv e
  intro j
  rw [hf, ha p _ hk]
  rfl

theorem akData_of_permutations (hp : AKPhysicalEquivStatement) (hi : AKIidPermStatement)
    (ht : AKTreePermStatement) (he : AKExtraEquivStatement) : AKDataEquivStatement := by
  intro p d L i π hπ
  obtain ⟨e, hE⟩ := hp p d L π hπ
  refine ⟨Prod.map (fun z => z ∘ e) (akPullTree π), ?_, ?_⟩
  · have : IsProbabilityMeasure (treeLaw d L) := by
      unfold treeLaw markedLaw
      infer_instance
    exact (hi _ e).prod (ht d L π (hi _ π))
  · dsimp only
    intro ω σ
    have ha : amp d L i ∅ ∘ π = amp d L i ∅ := by
      funext x
      simp only [Function.comp_apply, amp, Finset.notMem_empty, or_false]
    have heq := he d L π (amp d L i ∅) ω.2 σ
    rw [ha] at heq
    dsimp only [auxSpin, Prod.map]
    rw [hE, heq]

theorem akReplicaMap : AKReplicaMapStatement := by
  intro X _ G G' f hf
  refine ⟨measurable_pi_iff.mpr fun j => hf.measurable.comp (measurable_pi_apply j), ?_⟩
  have h := Measure.infinitePi_map_pi (fun _ : ℕ => G.toMeasure)
    (f := fun _ => f) (fun _ => hf.measurable)
  simp only [hf.map_eq] at h
  exact h

theorem akSymmetry_of_transport (hs : SpinKernelStatement) (ha : AKPinnedAtomStatement)
    (hk : AKKernelStatement) (he : AKEvalStatement) (hd : AKDataEquivStatement)
    (hm : AKPinMapStatement) (hr : AKReplicaMapStatement) : AKSymmetryStatement := by
  intro p d L i B n F hF π hπ
  let K := auxSpin p (torusK d L) (amp d L i ∅)
  obtain ⟨R, hR, hH⟩ := hd p d L i π hπ
  have ht := he d L n F hF
  have heval : Measurable (fun ω => akEval F (K.conditionPlus B ω)) :=
    ht.2.1.comp (hk p d L _ _ B).1
  refine Eq.trans ?_ (akIntegral_of_preserving hR heval)
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  have hpin := hm _ π B (K.hamiltonian ω) (K.hamiltonian (R ω)) (hH ω) (ha hs _)
  have hrep := hr _ (K.conditionPlus (B.image π) ω) (K.conditionPlus B (R ω)) _ hpin
  exact akIntegral_of_preserving hrep ht.1

end Parisi
