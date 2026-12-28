module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem form_mass_nonneg {d : Dim} {L : Side} (F : Form d L) : 0 ≤ F.mass := by
  unfold Form.mass
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

private theorem small_product_parity {d : Dim} {L : Side} (r : Torus d L)
    (F G : Form d L)
    (hval : ∀ σ x, (lcTimes F G).value σ x = F.value σ x * G.value σ x)
    (hF : IsEven r F.value) :
    (IsOdd r G.value → IsOdd r (lcTimes F G).value) ∧
      (IsEven r G.value → IsEven r (lcTimes F G).value) := by
  constructor
  · intro hG σ x
    rw [hval, hval, hF σ x, hG σ x, mul_neg]
  · intro hG σ x
    rw [hval, hval, hF σ x, hG σ x]

public theorem LCFormSmallProductStep : Parisi.LCFormSmallProductStepStatement := by
  intro hSites hSums d L F G n R hF hG
  have hSmall : (lcTimes F G).Small n R := by
    refine ⟨hSites F G n R hF.1 hG.1, ?_⟩
    rw [(hSums F G).1]
    calc F.mass * G.mass ≤ 1 * G.mass :=
          mul_le_mul_of_nonneg_right hF.2 (form_mass_nonneg G)
      _ = G.mass := one_mul _
      _ ≤ 1 := hG.2
  refine ⟨hSmall, fun r hr => ?_⟩
  exact small_product_parity r F G (hSums F G).2 hr

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFormSmallProductStep : Parisi.LCFormSmallProductStepStatement := Parisi.LocalChain.Proofs.LCFormSmallProductStep
