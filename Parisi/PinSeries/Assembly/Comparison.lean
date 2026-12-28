module
public import Parisi.PinSeries.Statements.Comparison

public section
open MeasureTheory
namespace Parisi
open Contracts Spatial

theorem psFiniteComparison_of_returns (spin : SpinKernelStatement) (basic : PsBasicsStatement)
    (read : PsReadComparisonStatement) (pinnedRule : PsEPinnedStatement)
    (zeroSpin : PsZeroSpinStatement) (zeroRep : PsZeroReplicaStatement)
    (zeroH : PsZeroHamiltonianStatement) (cost : PsCostStatement)
    (ordinary : PsOrdinaryRuleStatement) (inv : PsInverseReturnStatement)
    (ext : PsExteriorReturnStatement) : PsFiniteComparisonStatement := by
  intro p d L I J _ _ _ A w B M hw hA hm n U hU hn
  have hD : 0 ≤ psD p B.card := mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (add_nonneg p.ht.le p.hγ.le) zero_le_one)
  have cmp := read d L I J A w B M _ hw hD hA n
  have hi : psInitial M (psG A w) B := by
    intro z
    have hz := zeroSpin spin d L B _ (zeroH d L I J A w B M hm z)
    exact ⟨hz.1, zeroRep basic.2.1 d L B _ hz.2⟩
  have hp : ∀ z, 0 < (psG A w z).toMeasure.real (pinEvent B) := by
    intro z
    exact ENNReal.toReal_pos ((spin.1 _ (psH A w z)).2.2.2.2 B).1.ne'
      (measure_ne_top _ _)
  obtain ⟨hf, hh⟩ := ordinary pinnedRule basic.2.2.2.1 d L I (psG A w) M B _ n U hp cmp hU hn
  exact ⟨hf.1, hh.1, fun q hq =>
    ⟨(cmp U hU hn q hq).1, inv cost p d L I _ M B n U hn hi hf q hq (cmp U hU hn q hq)⟩,
    fun he => ext cost p d L I _ M B n U he hi hf hh⟩

end Parisi
