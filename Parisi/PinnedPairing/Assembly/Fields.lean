module
public import Parisi.PinnedPairing.Statements.Fields

public section
namespace Parisi
open Spatial

theorem ppShift_of_projection (project : ppProjectionCovStatement) : ppShiftStatement := by
  intro d L S r n R geo spec ok
  obtain ⟨_, _, _, _, ha, hb, _⟩ := ok
  have h : ppCov n (highField S.s S.a S.a') :=
    project S.s S.a S.a' n (high d L) geo spec.2.2.2.1 ha hb
  refine ⟨fun x => h.1 (x + S.b), ?_⟩
  intro σ a x
  exact (h.2 σ a (x + S.b)).trans (congrArg _ (add_assoc a x S.b).symm)

theorem ppGradCov_of_projection (project : ppProjectionCovStatement) : ppGradCovStatement := by
  intro d L geo spec
  exact ⟨project (unit d L) 0 1 2 (low d L) geo spec.2.2.2.2.1 (by omega) (by omega),
    project (unit d L) 0 1 2 (high d L) geo spec.2.2.2.1 (by omega) (by omega)⟩

theorem ppActCov_of_slots (form : ppFormStatement) (slots : ppMatrixSlotsStatement)
    (actCov : ppActionStatement) : ppActCovStatement := by
  intro d L J r n R Y chain ok h
  exact actCov J r n R Y chain ok
    (slots J n fun C hC => (form C n R (ok C hC).1).1.1) h

theorem ppSpinEnergy_of_sign : ppSpinEnergyStatement := by
  intro d L σ a b
  have hs : ∀ v : Bool, sign v ^ 2 = 1 := by intro v; cases v <;> simp [sign]
  simp [sizeSq, u, mul_pow, hs]

theorem ppHighEnergy_of_projection (diffBound : ppDiffEnergyStatement)
    (project : ppProjectionEnergyStatement) : ppHighEnergyStatement := by
  intro d L spec
  have op := spec.2.2.2.1.2.2.1
  have hk := spec.2.2.2.2.2.2.2.2.1
  have h : ∀ S : Shift d L, ppEnergy S.field 4 := fun S =>
    project (high d L) S.s S.b S.a S.a' op hk (diffBound S.s)
      (fun σ => ppSpinEnergy_of_sign σ S.a S.a')
  have he : (ppAxis d L).field = gradHi d L := by
    funext σ x
    change highField (unit d L) 0 1 σ (x+0) = highField (unit d L) 0 1 σ x
    rw [add_zero]
  exact ⟨h, he ▸ h (ppAxis d L)⟩

theorem ppGradEnergy_of_low (diffBound : ppDiffEnergyStatement) (lowId : ppLowStatement)
    (lowBound : ppLowEnergyStatement) : ppGradEnergyStatement := by
  intro d L spec chain
  obtain ⟨h, e⟩ := lowId d L chain
  rw [h] at e
  exact lowBound d L spec e (diffBound (unit d L)) (fun σ => ppSpinEnergy_of_sign σ 0 1)

theorem ppOrdinarySize_of_energy (form : ppFormStatement) (shift : ppShiftStatement)
    (cov : ppActCovStatement) (highBound : ppHighEnergyStatement)
    (chainBound : ppChainEnergyStatement) (cs : ppCauchyStatement) : ppOrdinarySizeStatement := by
  intro d L F e r m n v R geo spec chain small ok
  obtain ⟨hf, hf'⟩ := form F n R small
  have hy := cov e.chain r n R _ chain ok.1 (shift e.shift r n R geo spec ok.2.2.2)
  have h := chainBound e.chain r n R _ spec chain ok.1 ((highBound spec).1 e.shift)
  exact ⟨fun σ τ hst => congrArg₂ (· * ·) (hf.1 0 σ τ hst) (hy.1 0 σ τ hst),
    cs _ _ n hf hy hf' h⟩

theorem ppCrossSize_of_energy (cov : ppGradCovStatement) (lo : ppGradEnergyStatement)
    (hi : ppHighEnergyStatement) (cs : ppCauchyStatement) : ppCrossSizeStatement := by
  intro d L geo spec chain
  obtain ⟨hf, hg⟩ := cov d L geo spec
  exact ⟨fun σ τ h => congrArg₂ (· * ·) (hf.1 0 σ τ h) (hg.1 0 σ τ h),
    cs _ _ 2 hf hg (lo spec chain) (hi spec).2⟩

end Parisi
