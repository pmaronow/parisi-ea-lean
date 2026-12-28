module
public import Parisi.GuerraFinite.Statements.Bonds

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

public theorem GFProdSum : Parisi.GFProdSumStatement := by
  unfold Parisi.GFProdSumStatement
  intro X Y _ _ μ ρ _ _ f g hf hg
  have hf' : Integrable (fun z : X × Y => f z.1) (μ.prod ρ) := hf.comp_fst ρ
  have hg' : Integrable (fun z : X × Y => g z.2) (μ.prod ρ) := hg.comp_snd μ
  refine ⟨hf'.add hg', ?_⟩
  rw [integral_add hf' hg', integral_fun_fst, integral_fun_snd, probReal_univ, probReal_univ,
    one_smul, one_smul]

end Parisi.GuerraFinite.Proofs
