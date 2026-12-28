module
public import Parisi.AuxLevel.Statements.Observables

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma psiLevel_coord_measurable (p : Parameters) (d : Dim) (L : Side) (j : ℕ)
    (hg : ∀ i, Measurable (fun z : ALInput d L => levelGradient p z j i))
    (σ : ALSpin d L) (i : Torus d L) :
    Measurable (fun z : ALInput d L => psiLevel p j z σ i) := by
  have hrw : (fun z : ALInput d L => psiLevel p j z σ i) =
      fun z => ∑ y, centered d L i y * (sign (σ y) * levelGradient p z j y) := by
    funext z
    rfl
  rw [hrw]
  refine Finset.measurable_sum _ (fun y _ => ?_)
  exact ((hg y).const_mul (sign (σ y))).const_mul (centered d L i y)

private lemma sizeSq_le_envelope (d : Dim) (L : Side) (F : ALInput d L → Vec d L)
    (hF : ∀ z, sizeSq (F z) ≤ alN d L) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, sizeSq (F z) ≤ C * (1 + ‖z‖) ^ 2 := by
  refine ⟨|alN d L| + 1, by positivity, fun z => ?_⟩
  have h2 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by
    nlinarith [norm_nonneg z]
  calc sizeSq (F z) ≤ alN d L := hF z
    _ ≤ |alN d L| := le_abs_self _
    _ ≤ (|alN d L| + 1) * 1 := by linarith [abs_nonneg (alN d L)]
    _ ≤ (|alN d L| + 1) * (1 + ‖z‖) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)

public theorem ALPsiVec : Parisi.ALPsiVecStatement := by
  unfold Parisi.ALPsiVecStatement
  intro p d L hreg j hj hbound σ
  have hg : ∀ i, Measurable (fun z : ALInput d L => levelGradient p z j i) :=
    fun i => hreg.2.1 j hj i
  refine ⟨fun i => psiLevel_coord_measurable p d L j hg σ i, ?_⟩
  exact sizeSq_le_envelope d L (fun z => psiLevel p j z σ) (fun z => hbound z σ)

end Parisi.AuxLevel.Proofs
