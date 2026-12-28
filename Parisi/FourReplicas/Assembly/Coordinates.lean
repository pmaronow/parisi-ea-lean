module
public import Parisi.FourReplicas.Statements.Coordinates
public import Parisi.FourReplicas.Statements.Pivot
public import Parisi.Main.Interface

public section
noncomputable section
open MeasureTheory
namespace Parisi
open Main Contracts

theorem fourSigned_of_power (hp : FourSignedPowerStatement) : FourSignedStatement := by
  intro ν
  have h₁ : (∫ x, x.val ∂(onSigned ν).toMeasure) = moment ν 1 := by
    simpa only [pow_one] using (hp.2 ν 1).2.2
  have h₂ := (hp.2 ν 2).2.2
  exact ⟨h₁, h₂, by unfold varOf; rw [h₁, h₂]⟩

theorem fourIdentity_of_single_signed (hs : FourSingleStatement) (hp : FourSignedStatement) :
    FourIdentityStatement := by
  intro ν Λ h
  let f : C(Signed, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨h₁, h₂, hv⟩ := hp ν
  have he : pairMoment Λ .same = moment ν 2 := ((hs ν Λ h.1 f).2).trans h₂
  have ht := h.2 f
  change pairMoment Λ .share =
      ((∫ x, x.val ^ 2 ∂(onSigned ν).toMeasure) + (∫ x, x.val ∂(onSigned ν).toMeasure) ^ 2) / 2 ∧
    pairMoment Λ .separate =
      ((∫ x, x.val ^ 2 ∂(onSigned ν).toMeasure) + 2 * (∫ x, x.val ∂(onSigned ν).toMeasure) ^ 2) / 3 at ht
  rw [h₁, h₂] at ht
  exact ⟨he, ht.1, ht.2, hv⟩

theorem fourReplicas_of_tests_identity (ht : FourTestsStatement) (hi : FourIdentityStatement) :
    FourReplicasStatement := by
  intro ν Λ hΛ
  have h := ht ν Λ hΛ
  exact ⟨h, hi ν Λ h⟩

end Parisi
