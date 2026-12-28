module

public import Parisi.Concavity.Statements.Calculus
public import Parisi.Local.Interface

public section
namespace Parisi
open Local Set Contracts

theorem ccDerivative_of_affine_rate (hp : CcPressureStatement) (hv : CcPathStatement)
    (ha : CcAffineAdapterStatement) (hr : CcRateStatement) : CcDerivativeStatement := by
  intro V _ _ h s w hh hs hw u hu
  rw [← hr V h s w u]
  exact ha hp hv V h s w hh hs hw u hu

theorem ccTangent_of_line_derivative (hc : CcConcaveStatement) (hl : CcLineStatement)
    (hd : CcDerivativeStatement) : CcTangentStatement := by
  intro V _ _ h s w hh hs hw
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have ht := (hl hc V h s w hh hs hw).slope_le_of_hasDerivWithinAt h0 h1 zero_lt_one
    (hd V h s w hh hs hw 0 h0)
  simpa only [slope_def_field, sub_self, sub_zero, zero_mul, one_mul, zero_add,
    add_zero, div_one] using ht

theorem concavity_of_calculus (hc : CcConcaveStatement) (hm : CcContinuousStatement)
    (ht : CcTangentStatement) (hd : CcDerivativeStatement) : ConcavityStatement := by
  intro V _ _ h hh
  exact ⟨hc V h hh, hm V h hh, fun s w hs hw =>
    ⟨ht V h s w hh hs hw, hd V h s w hh hs hw⟩⟩

theorem concavity_of_model (hm : CcModelStatement) (hc : CcConcaveAdapterStatement)
    (hq : CcContinuousAdapterStatement) (hv : CcPathStatement) (hr : CcRateAdapterStatement)
    (ha : CcAffineAdapterStatement) (hl : CcLineStatement) : ConcavityStatement := by
  have conc := hc hm.1
  have der := ccDerivative_of_affine_rate hm.1 hv ha (hr hv hm.2)
  exact concavity_of_calculus conc (hq hm.2) (ccTangent_of_line_derivative conc hl der) der

end Parisi
