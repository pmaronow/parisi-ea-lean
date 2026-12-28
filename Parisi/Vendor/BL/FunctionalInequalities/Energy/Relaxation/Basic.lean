-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Energy.Form.Functional
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

noncomputable section

open Filter Topology

namespace FunctionalInequalities.Energy

universe u v

structure PreEnergy (X : Type u) where

  Test : Type v

  toAmbient : Test → X

  energy : Test → NNReal

namespace PreEnergy

variable {X : Type u} [TopologicalSpace X] (P : PreEnergy X)

def DenseRealization : Prop :=
  Dense (Set.range P.toAmbient)

def ApproximatingSequence (x : X) : Type max u v :=
  {f : ℕ → P.Test // Tendsto (fun n ↦ P.toAmbient (f n)) atTop (𝓝 x)}

def sequenceEnergy {x : X} (f : P.ApproximatingSequence x) : ENNReal :=
  liminf (fun n ↦ (P.energy (f.1 n) : ENNReal)) atTop

def sequentialRelaxation : Functional X where
  toFun x := ⨅ f : P.ApproximatingSequence x, P.sequenceEnergy f

theorem sequentialRelaxation_apply (x : X) :
    P.sequentialRelaxation x = ⨅ f : P.ApproximatingSequence x, P.sequenceEnergy f :=
  rfl

theorem sequentialRelaxation_le_sequenceEnergy {x : X} (f : P.ApproximatingSequence x) :
    P.sequentialRelaxation x ≤ P.sequenceEnergy f :=
  iInf_le _ f

def constantSequence (f : P.Test) : P.ApproximatingSequence (P.toAmbient f) :=
  ⟨fun _ ↦ f, tendsto_const_nhds⟩

theorem sequentialRelaxation_toAmbient_le (f : P.Test) :
    P.sequentialRelaxation (P.toAmbient f) ≤ (P.energy f : ENNReal) := by
  refine (P.sequentialRelaxation_le_sequenceEnergy (P.constantSequence f)).trans_eq ?_
  exact liminf_const (P.energy f : ENNReal)

theorem sequentialRelaxation_finiteAt_toAmbient (f : P.Test) :
    P.sequentialRelaxation.FiniteAt (P.toAmbient f) :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (P.sequentialRelaxation_toAmbient_le f)

theorem sequentialRelaxation_comp_le {Y : Type*} [TopologicalSpace Y]
    (Q : PreEnergy Y) (T : X → Y) (hT : Continuous T)
    (h : ∀ f : P.Test, ∃ g : Q.Test,
      Q.toAmbient g = T (P.toAmbient f) ∧ Q.energy g ≤ P.energy f) (x : X) :
    Q.sequentialRelaxation (T x) ≤ P.sequentialRelaxation x := by
  rw [P.sequentialRelaxation_apply]
  refine le_iInf fun s ↦ ?_
  choose g hreal henergy using fun n ↦ h (s.1 n)
  have hconv : Tendsto (fun n ↦ Q.toAmbient (g n)) atTop (𝓝 (T x)) := by
    simpa only [hreal, Function.comp_def] using (hT.tendsto x).comp s.2
  exact (Q.sequentialRelaxation_le_sequenceEnergy ⟨g, hconv⟩).trans
    (liminf_le_liminf (Eventually.of_forall fun n ↦ ENNReal.coe_le_coe.mpr (henergy n)))

theorem sequentialRelaxation_comp_le_mul {Y : Type*} [TopologicalSpace Y]
    (Q : PreEnergy Y) (T : X → Y) (hT : Continuous T) (κ : NNReal)
    (h : ∀ f : P.Test, ∃ g : Q.Test,
      Q.toAmbient g = T (P.toAmbient f) ∧ (Q.energy g : ENNReal) ≤ κ * P.energy f) (x : X)
    (hx : P.sequentialRelaxation x ≠ ⊤) :
    Q.sequentialRelaxation (T x) ≤ κ * P.sequentialRelaxation x := by
  have hne : Nonempty (P.ApproximatingSequence x) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have := hempty
    apply hx
    rw [P.sequentialRelaxation_apply]
    exact iInf_of_empty (fun s : P.ApproximatingSequence x ↦ P.sequenceEnergy s)
  rw [P.sequentialRelaxation_apply,
    ENNReal.mul_iInf' (fun htop ↦ absurd htop ENNReal.coe_ne_top) (fun _ ↦ hne)]
  refine le_iInf fun s ↦ ?_
  choose g hreal henergy using fun n ↦ h (s.1 n)
  have hconv : Tendsto (fun n ↦ Q.toAmbient (g n)) atTop (𝓝 (T x)) := by
    simpa only [hreal, Function.comp_def] using (hT.tendsto x).comp s.2
  refine (Q.sequentialRelaxation_le_sequenceEnergy ⟨g, hconv⟩).trans ?_
  refine (liminf_le_liminf (Eventually.of_forall fun n ↦ henergy n)).trans_eq ?_
  have hmono : Monotone fun a : ENNReal ↦ (κ : ENNReal) * a := fun _ _ hab ↦ mul_le_mul' le_rfl hab
  exact (hmono.map_liminf_of_continuousAt (fun n ↦ (P.energy (s.1 n) : ENNReal))
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt)).symm

theorem range_toAmbient_subset_relaxation_domain :
    Set.range P.toAmbient ⊆ P.sequentialRelaxation.domain := by
  rintro _ ⟨f, rfl⟩
  exact P.sequentialRelaxation_finiteAt_toAmbient f

theorem DenseRealization.dense_relaxation_domain (h : P.DenseRealization) :
    Dense P.sequentialRelaxation.domain :=
  h.mono P.range_toAmbient_subset_relaxation_domain

end PreEnergy

end FunctionalInequalities.Energy
