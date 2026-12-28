module

public import Parisi.PeriodicApproximation.Statements.Pairs
public import Parisi.PeriodicApproximation.Assembly.Cylinders
public import Parisi.PeriodicApproximation.Assembly.Witness
import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section
open MeasureTheory Filter Topology
namespace Parisi

theorem paPairTests_of_cylinders (hm : PaSingleMomentStatement)
    (hc : PaSpinCylindersStatement) : PaPairTestsStatement := by
  intro hw d x y
  obtain ⟨hx, hy, ht⟩ := hc d x y
  obtain ⟨X, hX⟩ := hm hw d {x,y} ⟨_, hx.1⟩ hx.2.1 hx.2.2
  obtain ⟨Y, hY⟩ := hm hw d {x,y} ⟨_, hy.1⟩ hy.2.1 hy.2.2
  obtain ⟨T, hT⟩ := hm hw d {x,y} ⟨_, ht.1⟩ ht.2.1 ht.2.2
  refine ⟨T ^ 2, (T - X * Y) ^ 2, fun G => ?_⟩
  change T G ^ 2 = _ ∧ (T G - X G * Y G) ^ 2 = _
  rw [hT G, hX G, hY G]
  exact ⟨rfl, rfl⟩

theorem paPairMap_of_pullback (hm : PaReplicaMapStatement) (hp : PaSpinPullbackStatement)
    (hc : PaSpinCylindersStatement) : PaPairMapStatement := by
  intro d L x y G
  obtain ⟨hx, hy, ht⟩ := hc d x y
  have h := hp d L G (hm d L).1
  refine ⟨(h _ ht.1).2.2, ?_⟩
  exact congrArg₂ (· - ·) (h _ ht.1).2.2
    (congrArg₂ (· * ·) (h _ hx.1).2.2 (h _ hy.1).2.2)

theorem paPairLimits_of_witness (hwit : PaWitnessStatement) (ht : PaPairTestsStatement)
    (hm : PaPairMapStatement) : PaPairLimitsStatement := by
  intro hs hw p d P
  obtain ⟨L, hl, hu, hlim⟩ := hwit hs hw p d P
  refine ⟨L, hl, hu, fun x y => ?_⟩
  obtain ⟨H, K, hHK⟩ := ht hw d x y
  have h₁ : (∫ G, H G ∂(infinite P).toMeasure) =
      ∫ G, twoPoint G x y ^ 2 ∂(infinite P).toMeasure :=
    integral_congr_ae (Eventually.of_forall fun G => (hHK G).1)
  have h₂ : (∫ G, K G ∂(infinite P).toMeasure) = corrSq (infinite P) x y :=
    integral_congr_ae (Eventually.of_forall fun G => (hHK G).2)
  rw [← h₁, ← h₂]
  constructor
  · refine (hlim H).congr' (Eventually.of_forall fun n => ?_)
    refine integral_congr_ae (Eventually.of_forall fun G => ?_)
    exact (hHK _).1.trans (congrArg (fun z : ℝ => z ^ 2) (hm d (L n) x y G).1)
  · refine (hlim K).congr' (Eventually.of_forall fun n => ?_)
    refine integral_congr_ae (Eventually.of_forall fun G => ?_)
    exact (hHK _).2.trans (congrArg (fun z : ℝ => z ^ 2) (hm d (L n) x y G).2)

theorem paPairs_of_limits (hl : PaPairLimitsStatement) (hn : PaNearStatement) :
    PaPairsStatement := by
  intro hg hs hw p a ε d hf P x y hxy
  obtain ⟨L, _, hu, hlim⟩ := hl hs hw p d P
  have he := (hu.eventually (hn hg d _ x y hxy)).mono fun n h =>
    hf (L n) _ _ h
  obtain ⟨h₁, h₂⟩ := hlim x y
  exact ⟨le_of_tendsto (h₁.sub_const (moment (parisiMeasure p) 2)).abs
      (he.mono fun _ h => h.1),
    le_of_tendsto (h₂.sub_const (variance p / 3)).abs (he.mono fun _ h => h.2)⟩

theorem paPairs_of_leaves (hm : PaReplicaMapStatement) (hl : PaMarginalStatement)
    (ht : PaStateIntegralStatement) (hs : PaSampleLawStatement)
    (hc : PaCylinderContinuousStatement) (ho : PaSpinCylindersStatement)
    (hp : PaSpinPullbackStatement) (hn : PaNearStatement) : PaPairsStatement :=
  paPairs_of_limits (paPairLimits_of_witness (paWitness_of_leaves hm hl ht)
    (paPairTests_of_cylinders (paSingleMoment_of_leaves hs hc) ho)
    (paPairMap_of_pullback hm hp ho)) hn

end Parisi
