module
public import Parisi.Lower.Statements.Goals
public import Parisi.Lower.Statements.Tests
public import Parisi.Lower.Statements.Blocks
public import Parisi.Lower.Statements.Topology
public import Parisi.Local.Interface
public import Parisi.Cascade.Interface
public import Parisi.Core.Interface
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Cascade Contracts

theorem lowerOrderIntegral_of_weak (weak : WeakLawsStatement) :
    LowerOrderIntegralStatement := by
  have : BorelSpace OrderLaw := (weak.1 UnitQ).1
  intro Y g hg
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem lowerDeletedSite_of_profile (profile : ProfileStatement) :
    LowerDeletedSiteStatement := by
  intro p C S hS i
  have hi := (profile p S.V S.K C S.valid hS).1 i
  exact ⟨hi.2.1, funext hi.2.2.2.2.2.1⟩

theorem lowerDeletedTest_of_extension (site : LowerDeletedSiteStatement)
    (extendTest : LowerCavityExtensionStatement) (gram : LowerEnclosedGramStatement)
    (value : LowerEnclosedValueStatement) (recursion : FiniteRecursionStatement)
    (orderInt : LowerOrderIntegralStatement) : LowerDeletedTestStatement := by
  intro p C h
  obtain ⟨g, hg⟩ := extendTest p C h
  refine ⟨⟨fun q => g q.2, g.continuous.comp continuous_snd⟩, ?_, ?_,
    fun Y => orderInt Y _ ((recursion.1 p).1.1 h)⟩
  · intro S hS
    apply congrArg (mean (V := S.V))
    funext i
    obtain ⟨hi, he⟩ := site p C S hS i
    exact (hg _ hi).trans (congrFun he h).symm
  · intro ν
    exact (hg _ (gram C ν).2).trans (value p C ν h)

theorem lowerPointwise_of_test (test : LowerDeletedTestStatement) :
    LowerPointwiseStatement := by
  intro p C D hD Y hY h
  obtain ⟨f, hbar, hphi, _⟩ := test p C h
  have hlim := hY f
  have hf := fun n => hbar (D n) (hD.1 n)
  simp only [hf, hphi] at hlim
  exact hlim

theorem lowerEnclosedSquare_of_marginal (classification : CascadeClassificationStatement)
    (inc : LowerInclusionStatement) (pull : LowerSquareInclusionStatement)
    (marginal : LowerSquareMarginalStatement) : LowerEnclosedSquareStatement := by
  intro C ν
  exact (pull C (rpc ν) (inc C).1 (inc C).2).trans
    (marginal ν (rpc ν) (classification.1 ν).1.2.2.2).2

theorem lowerMomentIntegral_of_continuous (orderInt : LowerOrderIntegralStatement) :
    LowerMomentIntegralStatement := by
  intro Y
  let f : C(UnitQ, ℝ) := ⟨fun q => q.val ^ 2, continuous_subtype_val.pow 2⟩
  exact orderInt Y _ (ProbabilityMeasure.continuous_integral_continuousMap f)

theorem lowerSecondLimit_of_test (profile : ProfileStatement) (test : LowerSquareTestStatement)
    (value : LowerEnclosedSquareStatement) (momentInt : LowerMomentIntegralStatement) :
    LowerSecondLimitStatement := by
  intro p C D hD Y hY
  refine ⟨momentInt Y, ?_⟩
  let f : C(Law (Overlaps C.val) × Law (Overlaps C.val), ℝ) :=
    ⟨fun q => secondTest C q.1, (test C).1.comp continuous_fst⟩
  have hlim := hY f
  have he (ν : OrderLaw) : f (enclosed C ν, enclosed C ν) = moment ν 2 := value C ν
  have hm (n : ℕ) :
      mean (fun i => f (fullLaw p C (D n).K i, minusLaw p C (D n).K i)) =
        second p (D n).K :=
    (profile p _ (D n).K C (D n).valid (hD.1 n)).2.2.2.symm
  simp only [hm, he] at hlim
  exact hlim

end Parisi
