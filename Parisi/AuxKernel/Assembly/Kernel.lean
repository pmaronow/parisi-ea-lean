module
public import Parisi.AuxKernel.Statements.Kernel

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

theorem akExtraMeas_of_countable (ht : AKTwistMeasStatement)
    (hc : AKCountableIntegralStatement) : AKExtraMeasStatement := by
  intro d L a σ
  exact hc (Leaves d) (Tree d L) Prod.fst measurable_fst
    (fun τ α => twist a (leafField τ α) σ) (ht d L a σ)

theorem akEnergyMeas_of_extra (he : AKExtraMeasStatement) : AKEnergyMeasStatement := by
  intro p d L K a σ
  have hm : Measurable (fun ω : Env d L => profileEnergy p K ω.1 σ) := by
    unfold profileEnergy amplitudeEnergy
    fun_prop
  exact hm.add (((he d L a σ).comp measurable_snd).log)

theorem akKernel_of_energy (hs : SpinKernelStatement)
    (he : AKEnergyMeasStatement) : AKKernelStatement := by
  intro p d L K a B
  refine ⟨(hs.2.1 _ _ (auxSpin p K a) (he p d L K a)).2 B, ?_⟩
  intro ω
  have h := ((hs.1 _ ((auxSpin p K a).hamiltonian ω)).2.2.2.2 B).1
  exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

theorem akMarginal_of_atoms (hs : SpinKernelStatement)
    (h : AKPinnedAtomStatement) : AKMarginalStatement := by
  classical
  intro p d L K a B ω hω mass
  let H := (auxSpin p K a).hamiltonian ω
  have he (σ) : mass σ = if σ ∈ pinEvent B then Real.exp (H σ) else 0 := by
    dsimp only [mass, H, auxSpin]
    simp_rw [Real.exp_add, integral_const_mul, Real.exp_log (hω σ).2]
    rfl
  constructor
  · refine Finset.sum_pos' (fun σ _ => ?_) ⟨fun _ => true, Finset.mem_univ _, ?_⟩
    · rw [he]
      split
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · rw [he, ite_eq_left (show (fun _ => true) ∈ pinEvent B from fun _ _ => rfl)]
      exact Real.exp_pos _
  · intro σ
    simp_rw [he]
    exact h hs _ H B σ

end Parisi
