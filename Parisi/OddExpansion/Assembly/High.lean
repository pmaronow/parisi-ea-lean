module
public import Parisi.OddExpansion.Statements.High
import Mathlib.Tactic.Positivity

public section
namespace Parisi
open Spatial

theorem oeOperator_of_sample (hs : oeSampleStatement) (ha : oeApplyFirstStatement)
    (hc : oeCSStatement) (ho : oeOpMeanStatement) : oeOperatorStatement := by
  intro p d L hl i n R r F Z J a hf hz hj h0 hop
  obtain ⟨q, hq, he⟩ := hl i ∅ n
  have hy := ha d L J r n R hj Z hz
  obtain ⟨hfy, hff⟩ := hs d L n p i q he F _ hf hy
  have hzz := (hs d L n p i q he Z Z hz hz).2
  unfold pairing
  rw [hfy, hff, hzz]
  exact (hc d L n q hq F _).trans
    (mul_le_mul_of_nonneg_left (ho d L n q hq J Z a h0 hop) (Real.sqrt_nonneg _))

theorem oeHigh_of_operator (hop : oeOperatorStatement) (hs : oeShiftFirstStatement)
    (hl : oeLengthStatement) (hz : oeHighSizeStatement) : oeHighStatement := by
  intro p d L law he hc i hh e r m n v R F hok hr hf
  have hj := hok.1
  have hshift := hok.2.2.2
  have hnorm := (hc.2 e.chain r _ _ hj).2.1
  have hf' : FieldFirst (n+4*m) F := fun x σ τ h =>
    hf x σ τ (fun a ha => h a (lt_of_lt_of_le ha (Nat.le_add_right _ _)))
  have hη := he.1
  have hpair := hop p d L law i _ _ r F _ e.chain ((2 * eta d)^(len e.chain))
    hf' (hs d L e.shift r _ _ hshift) hj (by positivity) (fun σ => (hnorm σ).1)
  exact hpair.trans (hz d L p i F _ R e.shift.s e.shift.field he (hl d L _) hr
    (hh.1 _ r _ _ hshift).2.1)

theorem oeSignals_of_high (hb : oeListBoundStatement) (hh : oeHighStatement) :
    oeSignalsStatement := by
  intro p d L law he hc i hi c E N r m n R F ht hf
  have hw : 0 ≤ w d (len N.chain) := by
    unfold w
    split
    · exact zero_le_one
    · exact he.1
  have hf0 : 0 ≤ rms p i F := Real.sqrt_nonneg _
  refine hb _ E.signals (fun e => pairing p i F e.chain e.shift.field) _ _
    (by positivity) ht.2.1 ?_
  intro u hu
  obtain ⟨hok, hj, _, hr⟩ := ht.2.2.2 u hu
  rw [← hj]
  exact hh p d L law he hc i hi _ r m n _ R F hok hr hf

end Parisi
