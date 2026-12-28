module
public import Parisi.StarGeometry.Statements.Rates

public section
open Filter
namespace Parisi

theorem sgSmall_of_parts (large : sgLogLargeStatement) (cost : sgPowerCostStatement)
    (decay : sgDecayStatement) : sgSmallStatement := by
  intro C hC
  apply (large C).mono
  intro d h
  obtain ⟨hs, hc⟩ := cost (Real.log d.val) h.1
  exact ⟨h.1, hs, fun b t hb ht h₁ h₂ =>
    decay C (Real.log d.val) b t hC h.1 h.2 (hc b t hb ht h₁ h₂)⟩

end Parisi
