module
public import Parisi.ScalarSmoothing.Statements.Comparison

public section
namespace Parisi.ScalarSmoothing

theorem lipIntegrable_of_kernel (kernel : KernelStatement) : LipIntegrableStatement :=
  fun θ hθ s hs f hf h => ⟨kernel.2.1 s hs f hf h, kernel.2.2.1 θ hθ s hs f hf h⟩

theorem order_of_upper (upper : UpperComparisonStatement) : OrderStatement := by
  intro θ hθ s hs f g h hf hg hfg
  simpa only [add_zero] using upper θ hθ s hs f g h hf hg 0 (by simpa only [add_zero] using hfg)

theorem contraction_of_upper (upper : UpperComparisonStatement) : ContractionStatement := by
  intro θ hθ s hs f g h hf hg C _ bound
  apply abs_sub_le_iff.mpr
  exact ⟨sub_le_iff_le_add'.mpr (upper θ hθ s hs f g h hf hg C
           (fun x => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (bound x)).1)),
         sub_le_iff_le_add'.mpr (upper θ hθ s hs g f h hg hf C
           (fun x => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (bound x)).2))⟩

end Parisi.ScalarSmoothing
