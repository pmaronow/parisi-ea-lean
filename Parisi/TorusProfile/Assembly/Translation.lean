module
public import Parisi.TorusProfile.Statements.Translation
public import Parisi.TorusProfile.Statements.Disorder
public import Parisi.Core.Interface

public section
open MeasureTheory
namespace Parisi
open Contracts

theorem tpNoiseLaw_of_reindex (reindex : tpReindexStatement) : tpNoiseLawStatement := by
  intro p d L a
  let _ : ∀ j : Option (Axis d), IsProbabilityMeasure (tpFactor p j) := by
    intro j
    unfold tpFactor
    infer_instance
  exact reindex _ _ _ (Measure.infinitePi fun j : Option (Axis d) => tpFactor p j)
    (Equiv.addLeft a)

theorem tpBoltzmannMap_of_masses (spin : SpinKernelStatement)
    (mass : tpBoltzmannMassStatement) (atomic : tpAtomicMapStatement) :
    tpBoltzmannMapStatement := by
  intro V _ _ S bij meas H H' h
  exact atomic _ S bij meas _ _ (mass V S bij H H' h (spin.1 V H).2.2.1 (spin.1 V H').2.2.1)

theorem tpGibbsShift_of_energy (perm : tpShiftPermStatement) (shift : tpShiftEnergyStatement)
    (transport : tpBoltzmannMapStatement) : tpGibbsShiftStatement := by
  intro p d L a ω
  obtain ⟨bij, meas⟩ := perm d L a
  exact transport _ _ bij meas (energy p ω) (energy p (tpNoiseShift a ω)) (shift p d L a ω)

theorem tpTranslation_of_gibbs (spin : SpinKernelStatement) (perm : tpShiftPermStatement)
    (noise : tpNoiseLawStatement) (gibbsShift : tpGibbsShiftStatement)
    (lawMeas : tpLawMeasurableStatement) (invMap : tpInvariantMapStatement) :
    tpTranslationStatement := by
  intro p d L a
  have hs := (perm d L a).2
  have hm : Measurable (tpLawShift a) := lawMeas _ _ hs
  have hg := (spin.2.2.2 p d L).1
  exact ⟨hs, hm, invMap _ _ (disorder p d (Torus d L)) (tpNoiseShift a)
    (gibbs p) (tpLawShift a) (noise p d L a) hg hm (gibbsShift p d L a)⟩

end Parisi
