-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Energy.Relaxation.Basic
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

namespace FunctionalInequalities.Energy.PreEnergy

universe u v

variable {X : Type u} [AddCommGroup X] [Module ℝ X]
  (P : PreEnergy X) [AddCommGroup P.Test] [Module ℝ P.Test]

structure Quadratic : Prop where

  map_zero : P.toAmbient 0 = 0

  map_add : ∀ f g : P.Test, P.toAmbient (f + g) = P.toAmbient f + P.toAmbient g

  map_smul : ∀ (c : ℝ) (f : P.Test), P.toAmbient (c • f) = c • P.toAmbient f

  energy_zero : P.energy 0 = 0

  energy_smul : ∀ (c : ℝ) (f : P.Test),
    P.energy (c • f) = ‖c‖₊ ^ 2 * P.energy f

  parallelogram : ∀ f g : P.Test,
    P.energy (f + g) + P.energy (f - g) = 2 * P.energy f + 2 * P.energy g

namespace Quadratic

variable {P : PreEnergy X} [AddCommGroup P.Test] [Module ℝ P.Test]

def toAmbientₗ (h : P.Quadratic) : P.Test →ₗ[ℝ] X where
  toFun := P.toAmbient
  map_add' := h.map_add
  map_smul' := h.map_smul

@[simp]
theorem toAmbientₗ_apply (h : P.Quadratic) (f : P.Test) :
    h.toAmbientₗ f = P.toAmbient f :=
  rfl

theorem map_neg (h : P.Quadratic) (f : P.Test) :
    P.toAmbient (-f) = -P.toAmbient f :=
  h.toAmbientₗ.map_neg f

theorem map_sub (h : P.Quadratic) (f g : P.Test) :
    P.toAmbient (f - g) = P.toAmbient f - P.toAmbient g :=
  h.toAmbientₗ.map_sub f g

@[simp]
theorem energy_neg (h : P.Quadratic) (f : P.Test) : P.energy (-f) = P.energy f := by
  simpa using h.energy_smul (-1) f

variable [TopologicalSpace X]

theorem sequentialRelaxation_zero (h : P.Quadratic) : P.sequentialRelaxation 0 = 0 := by
  apply le_antisymm
  · simpa [h.map_zero, h.energy_zero] using
      P.sequentialRelaxation_toAmbient_le (0 : P.Test)
  · exact bot_le

end Quadratic

end FunctionalInequalities.Energy.PreEnergy
