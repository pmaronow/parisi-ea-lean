module
public import Parisi.Typical.Statements.Density

public section
open MeasureTheory Topology
open scoped NNReal
namespace Parisi
open Local Typical

theorem typicalUpperDense_of_lattice (interpolate : TypicalInterpolateStatement)
    (lattice : TypicalLatticeStatement) : TypicalUpperDenseStatement :=
  fun n => lattice (Upper n) (interpolate (Upper n))

theorem typicalFourierDense_of_stone (chars : TypicalCharactersStatement)
    (sep : TypicalSeparateStatement) (span : TypicalStarSpanStatement)
    (stone : TypicalStoneStatement) : TypicalFourierDenseStatement := by
  intro p
  obtain ⟨h0, ha, hs⟩ := chars p
  exact stone (character p) (sep p) (span (character p) h0 ha hs)

theorem typicalUpperMap_of_projections : TypicalUpperMapStatement := by
  intro n
  exact continuous_pi fun i => (continuous_apply i.val.2.val).comp
    (continuous_apply i.val.1.val)

theorem typicalMeanCont_of_param (param : TypicalParamIntegralStatement)
    (up : TypicalUpperMapStatement) : TypicalMeanContStatement := by
  intro P n
  exact param C(Upper n, ℝ) ℝ P (fun g R => g (upper n R))
    (continuous_fst.eval ((up n).comp continuous_snd))

theorem typicalCenteredCont_of_integral (param : TypicalParamIntegralStatement)
    (up : TypicalUpperMapStatement) (meanCont : TypicalMeanContStatement)
    (joint : TypicalJointIntegralStatement) : TypicalCenteredContStatement :=
  joint param up meanCont

theorem typicalCenteredLinear_of_contrast (up : TypicalUpperMapStatement)
    (contrast : TypicalContrastLinearStatement) (linear : TypicalLinearIntegralStatement) :
    TypicalCenteredLinearStatement :=
  linear up contrast

theorem typicalOldLimit_of_dense (dense : TypicalUpperDenseStatement)
    (meanCont : TypicalMeanContStatement)
    (cont : TypicalCenteredContStatement) :
    TypicalOldLimitStatement := by
  intro p P Q ht n hn g
  let s := {f : C(Upper n, ℝ) | ∃ K : ℝ≥0, LipschitzWith K f}
  have he : Set.EqOn (fun f => upperMean P f) (fun f => upperMean Q f) s :=
    fun f hf => (ht n hn f hf).1
  refine ⟨he.closure (meanCont P n) (meanCont Q n) (dense n g), fun ω => ?_⟩
  have hz : Set.EqOn (fun f => centered Q f (character p ω)) (fun _ => 0) s :=
    fun f hf => (ht n hn f hf).2 ω
  exact hz.closure ((cont Q n).comp (continuous_id.prodMk continuous_const))
    continuous_const (dense n g)

theorem typicalAllTests_of_span (oldTests : TypicalOldLimitStatement)
    (fourier : TypicalFourierDenseStatement) (extendSpan : TypicalExtendSpanStatement)
    (cont : TypicalCenteredContStatement)
    (lin : TypicalCenteredLinearStatement) :
    TypicalAllTestsStatement := by
  intro p P Q ht n hn g
  obtain ⟨he, hω⟩ := oldTests p P Q ht n hn g
  exact ⟨he, extendSpan (character p) (centered Q g) (fourier p)
    ((cont Q n).comp (continuous_const.prodMk continuous_id)) (lin Q n g) hω⟩

end Parisi
