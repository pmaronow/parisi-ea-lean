module
public import Parisi.FiniteRecursion.Statements.Tail

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

theorem treeMoment_of_paths (gauss : GaussianStatement) (path : PathLawStatement)
    (momentPath : PathMomentStatement) (fixed : FixedWeightStatement)
    (tilts : MarkTiltStatement) : TreeMomentStatement := by
  intro r m d hm hd
  have hi := (tilts r m d hm (-2)).2.1
  refine ⟨hi, ?_⟩
  unfold tree markedLaw at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [fixed gauss path momentPath r d hd]
  rw [integral_const, probReal_univ, one_smul]

theorem pointTail_of_masses (tilts : MarkTiltStatement) (split : MassSplitStatement)
    (recip : ReciprocalStatement) (second : SecondMomentStatement)
    (logIneq : RatioBoundStatement) : PointTailStatement := by
  intro r m d hm u
  have hg := fun c => (tilts r m d hm c).1
  filter_upwards [hg 1, hg (-1), hg (-2)] with wz hp hn hs
  rw [logMass, split r d u wz hp hn]
  exact logIneq u _ _ _ hp.2 hn.2 (recip r d wz hp hn) (second r d wz hn hs)

theorem innerTail_of_point (marks : MarkValueStatement) (lin : LinearMeanStatement)
    (tm : TreeMomentStatement) (point : PointTailStatement)
    (avg : AverageBoundsStatement) : InnerTailStatement := by
  intro r m d hm hd u
  obtain ⟨_, hf, ef⟩ := marks r m d hm u
  obtain ⟨hg, eg⟩ := lin r m d hm hd
  obtain ⟨hk, ek⟩ := tm r m d hm hd
  have H := avg (Tree r) (tree m) _ _ _ u hf hg (hk.const_mul (Real.exp (-2*u)))
    ((point r m d hm u).mono fun wz hz => by
      rw [sub_right_comm]
      exact hz)
  rw [ef, eg, integral_const_mul, ek, ← Real.exp_add, sub_right_comm] at H
  exact H

theorem atomicTail_of_inner (atoms : AtomicApproximationStatement)
    (gap : GapFactsStatement) (norm : NormalMomentStatement)
    (avg : AverageBoundsStatement) (root : RootAverageStatement)
    (inner : InnerTailStatement) (mean : RootLinearStatement) (err : RootExpStatement)
    (indicator : GapIndicatorStatement) (first : FirstMomentStatement) (dr : DriftStatement) :
    AtomicTailStatement := by
  intro p ν r q hq h
  obtain ⟨hf, ef⟩ := root p ν r q hq h
  obtain ⟨hg, eg⟩ := mean p r q h
  obtain ⟨hk, ek⟩ := err norm gap p r q hq.1 h
  have H := avg ℝ normal.toMeasure _ _ _ (p.t / 2 * (1 - moment ν 1)) hf hg hk
    (ae_of_all _ fun x => by
      rw [rootPay, ← dr indicator first p ν r q hq, add_sub_right_comm, add_sub_add_right_eq_sub]
      exact inner r _ _ (atoms.2.2 ν r q hq) (gap p r q hq.1).2.2.1 _)
  rw [← ef, eg] at H
  exact ⟨H.1, H.2.trans ek⟩

end Parisi.FiniteRecursion
