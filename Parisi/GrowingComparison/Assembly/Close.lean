module
public import Parisi.GrowingComparison.Statements.Close
public import Parisi.GrowingComparison.Assembly.High
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Spatial

theorem gcPinned_of_split (split : gcSplitStatement) (fields : gcFieldsStatement)
    (expand : gcExpandStatement) (cross : gcCrossStatement) (subtract : gcSubtractStatement)
    (collect : gcPinArithmeticStatement) : gcPinnedStatement := by
  intro p d L B A m q D T K E law near refl reg pair h hg even lowBound
  have eqn := fun i => expand p d L i B law (fields d L) (fun σ => split d L σ 0)
  have hZ := cross p d L B A m T K E near refl reg pair h.pair h.etaNonneg h.cross
  have hP : |gcP p .original B - gcP p .auxiliary B| ≤ gcFloor d m := even
  have leR : eta d ≤ gcLoss d := le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (subtract _ _ _ _ _ _ _ _ _ _ _ _ (eqn .original) (eqn .auxiliary) hP lowBound
    (hZ .original (hg _)) (hZ .auxiliary (hg _))).trans
    (collect _ _ _ _ _ _ _ _ h.floor h.large h.etaNonneg leR (hg _) (hg _))

theorem gcClose_of_pins (unpin : gcUnpinStatement) (auxError : gcAuxErrorStatement)
    (fourth : gcFourthStatement) : gcCloseStatement := by
  intro p a d L B C D T hc hm m K E h hg hi ha hp
  have hk : 0 ≤ K := le_trans (by norm_num : (0:ℝ) ≤ 128) h.large
  have raw := unpin _ _ _ _ _ _ _ _ hk (hi .original).2 (hi .auxiliary).1 hp
  have err := auxError _ _ _ _ _ h.large h.lossSmall (hg .auxiliary) ha h.floor
  have pay := fourth d (rounds a d) m C hm hc h.large
  exact raw.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pay.1 h.lossNonneg) (hg .original))
    (err.trans pay.2))

theorem gcPoint_of_close (lawOf : gcExpectationStatement) (dir : gcDirectionStatement)
    (fields : gcFieldsStatement) (init : gcInitialStatement) (ctrl : gcControlStatement)
    (highBound : gcHighTransferStatement) (lowBound : gcLowStatement)
    (pinned : gcPinnedStatement) (close : gcCloseStatement) : gcPointStatement := by
  intro geom p a c A d L B W U C D T hc ht hd htc sch star estimates first last
    recurs disc pins pair spec fourier chains facts aux
  have law := lawOf p d L facts
  have hg : ∀ i, 0 ≤ g p d L i := fun i => gcSquare_nonneg law i ∅ _ (fields d L).2.2
  have sum : 0 ≤ gSum p d L := add_nonneg (hg _) (hg _)
  have h := ctrl a U C D T d L ht hd htc sch.1 fourier estimates
  have highPin := highBound p d L B U _ _ law spec (dir geom d L).2.2 pins
    estimates.dim sch.1.1 estimates.upper (estimates.cost _ star.few)
    (estimates.rank _ star.few L fourier)
  have lowPin := lowBound geom p a c A d L B W D T _ _ law chains sch star recurs disc first sum h
  have pBound := pinned p d L B (8*A^2) _ _ D T _ _ law star.footprint.2.2.2.1
    star.footprint.2.2.2.2.1 (init p a c A d L B W sch star) pair h hg
    (star.even.trans estimates.small) lowPin
  exact last.2 _ (hg .original)
    (close p a d L B C D T hc sch.1.1 h hg highPin (aux.trans estimates.aux) pBound)

end Parisi
