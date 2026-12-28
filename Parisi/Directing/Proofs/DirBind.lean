module
public import Parisi.Directing.Statements.Sampling

namespace Parisi.Directing.Proofs

open MeasureTheory ProbabilityTheory

public theorem DirBind : Parisi.DirBindStatement := by
  unfold Parisi.DirBindStatement
  intro X Y _ _ μ K hK F hF

  have hF' : Integrable F ((Kernel.comp (⟨K, hK⟩ : Kernel X Y) (Kernel.const Unit μ)) ()) := hF
  have h1 := Integrable.integral_comp (η := (⟨K, hK⟩ : Kernel X Y))
    (κ := Kernel.const Unit μ) (a := ()) hF'
  have h2 := Kernel.integral_comp (η := (⟨K, hK⟩ : Kernel X Y))
    (κ := Kernel.const Unit μ) (a := ()) hF'
  exact ⟨h1, h2⟩

end Parisi.Directing.Proofs
