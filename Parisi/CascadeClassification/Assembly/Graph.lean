module
public import Parisi.CascadeClassification.Statements.Graph
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

public section
open MeasureTheory Set
namespace Parisi.CascadeClassification
open Cascade Contracts

theorem permutation_of_coordinates : PermutationStatement := by
  intro e
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (e j)).comp (continuous_apply (e i))

theorem invariantClosed_of_permutation (hp : PermutationStatement) :
    InvariantClosedStatement := by
  unfold InvariantClosedStatement
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun e => isClosed_eq (ProbabilityMeasure.continuous_map (hp e)) continuous_id

theorem ggClosed_of_observables (ho : ObservablesStatement) : GGClosedStatement := by
  unfold GGClosedStatement GG
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_iInter fun F => isClosed_iInter fun f => ?_
  obtain ⟨hF, hf, hc⟩ := ho n F f
  exact isClosed_eq (continuous_const.mul (hc n).2.2)
    ((hF.2.2.mul hf.2.2).add (continuous_finsetSum _ fun i _ => (hc i).2.2))

theorem unitLawClosed_of_constraints (hd : UnitClosedStatement) (hc : CarriedClosedStatement)
    (he : InvariantClosedStatement) (hg : GGClosedStatement) : UnitLawClosedStatement := by
  have hs : {P : Law Arr | UnitGG P} =
      {P : Law Arr | ∀ᵐ R ∂P.toMeasure, R ∈ unitArrays} ∩
      {P : Law Arr | ∀ e : Equiv.Perm ℕ, P.map (fun R i j => R (e i) (e j)) = P} ∩
      {P : Law Arr | GG P} := by
    ext P
    constructor
    · rintro ⟨⟨ha, hb⟩, hi, h⟩
      exact ⟨⟨ha.and hi, hb⟩, h⟩
    · rintro ⟨⟨ha, hb⟩, h⟩
      change ∀ᵐ R ∂P.toMeasure, Gram R ∧ ∀ i, (R i i).val = 1 at ha
      exact ⟨⟨ha.mono fun _ hz => hz.1, hb⟩, ha.mono fun _ hz => hz.2, h⟩
  unfold UnitLawClosedStatement
  rw [hs]
  exact ((hc _ hd).inter he).inter hg

theorem pairClosed_of_weak : PairClosedStatement := by
  intro hw
  have hp : Continuous (fun R : Arr => R 0 1) :=
    (continuous_apply 1).comp (continuous_apply 0)
  exact isClosed_eq ((ProbabilityMeasure.continuous_map hp).comp continuous_snd)
    (hw.2.2.2.2.2.1.comp continuous_fst)

theorem compactGraph_of_closed (hu : UnitLawClosedStatement) (hm : PairClosedStatement) :
    CompactGraphStatement := by
  intro hw
  have hs : cascadeGraph = Prod.snd ⁻¹' {P : Law Arr | UnitGG P} ∩
      {z : OrderLaw × Law Arr | z.2.map (fun R => R 0 1) = onSigned z.1} := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩,
      fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩
  rw [hs]
  exact ((hu.preimage continuous_snd).inter (hm hw)).isCompact

theorem compactGraph_of_leaves (hd : UnitClosedStatement) (hc : CarriedClosedStatement)
    (ho : ObservablesStatement) : CompactGraphStatement :=
  compactGraph_of_closed (unitLawClosed_of_constraints hd hc
    (invariantClosed_of_permutation permutation_of_coordinates) (ggClosed_of_observables ho))
    pairClosed_of_weak

theorem finiteWitness_of_samples : FiniteWitnessStatement := by
  intro hs ha ν hν
  obtain ⟨r, q, hq⟩ := ha.2.1 ν hν
  obtain ⟨P, _, hP⟩ := hs ν r q hq
  exact ⟨(ν, P), hP, rfl⟩

theorem existence_of_compactGraph (hg : CompactGraphStatement) (hf : FiniteWitnessStatement) :
    ExistenceStatement := by
  intro hs ha hw ν
  have hcl := ((hg hw).image continuous_fst).isClosed
  obtain ⟨⟨η, P⟩, hP, rfl⟩ := closure_minimal (hf hs ha) hcl (ha.1 ν)
  exact ⟨P, hP⟩

theorem singleValued_of_gram : SingleValuedStatement := by
  intro hu ν P Q hP hQ
  exact hu P Q ⟨hP.1, hP.2.1, hP.2.2.1⟩ ⟨hQ.1, hQ.2.1, hQ.2.2.1⟩
    (hP.2.2.2.trans hQ.2.2.2.symm)

end Parisi.CascadeClassification
