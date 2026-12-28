module
public import Parisi.Directing.Statements.Sampling
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

namespace Parisi.Directing.Proofs

private theorem signed_measurable : Measurable Parisi.signed := by
  unfold Parisi.signed
  exact continuous_projIcc.measurable

private theorem forget_measurable : Measurable Parisi.dirForget := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  unfold Parisi.dirForget
  exact measurable_subtype_coe.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

private theorem inner_measurable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (Parisi.dirInner (E := E)) := by
  unfold Parisi.dirInner
  exact signed_measurable.comp (measurable_fst.inner (𝕜 := ℝ) measurable_snd)

private theorem array_measurable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (Parisi.dirArray (E := E)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  by_cases h : i = j
  · have hc : (fun v : ℕ → E => Parisi.dirArray v i j) = fun _ => (1 : ℝ) := by
      funext v
      simp [Parisi.dirArray, h]
    rw [hc]
    exact measurable_const
  · have hc : (fun v : ℕ → E => Parisi.dirArray v i j) = fun v => inner ℝ (v i) (v j) := by
      funext v
      simp [Parisi.dirArray, h]
    rw [hc]
    exact (measurable_pi_apply i).inner (measurable_pi_apply j)

public theorem DirCoordinates : Parisi.DirCoordinatesStatement := by
  unfold Parisi.DirCoordinatesStatement
  refine ⟨signed_measurable, forget_measurable, ?_⟩
  intro E _ _ _ _ _
  exact ⟨inner_measurable E, array_measurable E⟩

end Parisi.Directing.Proofs
