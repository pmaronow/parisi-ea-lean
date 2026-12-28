module
public import Parisi.SwapRemainder.Statements.Taylor

public section
namespace Parisi

theorem sRTaylorBound_of_integral (hi : SRTaylorIntegralStatement)
    (hk : SRTaylorKernelStatement) : SRTaylorBoundStatement := by
  intro m f M hm hf hb
  obtain ⟨hint,heq⟩ := hi m f hm hf
  rw [heq]
  exact hk m f M hint hb

end Parisi
