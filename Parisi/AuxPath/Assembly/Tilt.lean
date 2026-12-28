module
public import Parisi.AuxPath.Statements.Tilt

public section
open MeasureTheory
namespace Parisi
open AuxPath

theorem auxPathTilt_of_leaves
    (norm : auxPathNormalizeStatement)
    (dom : auxPathLocalDomStatement)
    (diff : auxPathIntegralJetStatement)
    (quot : auxPathQuotientStatement)
    (bounds : auxPathTiltBoundsStatement)
    (estimate : auxPathRateBoundStatement) : auxPathTiltStatement := by
  intro A _ μ m b c f g h hfg
  obtain ⟨reg, hd⟩ := diff dom A μ m b c f g h hfg
  have hn := fun t => norm A μ m (f t) hfg.1 (reg t)
  have hq := quot A μ m f g h hfg.1 hn hd
  exact ⟨fun t => ⟨reg t, hn t⟩, fun t =>
    ⟨(hq t).1, (hq t).2, estimate bounds A μ m b c f g h hfg t (hn t)⟩⟩

end Parisi
