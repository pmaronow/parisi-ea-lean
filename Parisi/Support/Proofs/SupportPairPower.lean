module
public import Parisi.Support.Statements.Recurrence

namespace Parisi.Support.Proofs

open MeasureTheory

private theorem integrable_signed_cont (f : C(Parisi.Signed, ℝ)) (μ : Measure Parisi.Signed)
    [IsFiniteMeasure μ] : Integrable (fun x => f x) μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_one_sub_signed (f : C(Parisi.Signed, ℝ)) (ν : Parisi.Law Parisi.Signed) :
    ∫ x, (1 - f x) ∂ν.toMeasure = 1 - Parisi.supportValue f ν := by
  unfold Parisi.supportValue
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_signed_cont f _), integral_const]
  simp

public theorem SupportPairPower : Parisi.SupportPairPowerStatement := by
  unfold Parisi.SupportPairPowerStatement
  intro Λ Q hQ f n
  let g : C(Parisi.Signed, ℝ) := ⟨fun x => 1 - f x, continuous_const.sub f.continuous⟩
  have hmom : (∫ ν, ∏ _j : Fin n, ∫ x, g x ∂ν.toMeasure ∂Q.toMeasure) =
      ∫ R, ∏ j : Fin n, g (R (2 * j.val) (2 * j.val + 1)) ∂Λ.toMeasure :=
    hQ n (fun _ => g)
  calc Parisi.supportPower Q f n
      = ∫ ν, ∏ _j : Fin n, ∫ x, g x ∂ν.toMeasure ∂Q.toMeasure := by
        unfold Parisi.supportPower
        congr 1
        funext ν
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact congrArg (· ^ n) (integral_one_sub_signed f ν).symm
    _ = ∫ R, ∏ j : Fin n, g (R (2 * j.val) (2 * j.val + 1)) ∂Λ.toMeasure := hmom
    _ = ∫ R, Parisi.supportPairs f n R ∂Λ.toMeasure := rfl

end Parisi.Support.Proofs

public theorem Parisi.SupportPairPower : Parisi.SupportPairPowerStatement :=
  Parisi.Support.Proofs.SupportPairPower
