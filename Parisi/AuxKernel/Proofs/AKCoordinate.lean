module
public import Parisi.AuxKernel.Statements.Adapters

namespace Parisi.AuxKernel.Proofs

open MeasureTheory

private theorem expNorm_of_cap {S : Type} [SeminormedAddCommGroup S] [MeasurableSpace S]
    (μ : Measure S) (h : ∀ c : ℝ, Integrable (fun u : S => Real.exp (c * ‖u‖)) μ) :
    OAI.IsingPerceptron.ExponentialNormMoments μ :=
  h

private theorem akB_cascadeExponents (d : Parisi.Dim)
    (hv : Parisi.Cascade.ValidLevels (Parisi.Spatial.exponent d)) :
    OAI.IsingPerceptron.CascadeExponents (Parisi.Spatial.depth d) (Parisi.akB d) := by
  obtain ⟨hmono, hbound⟩ := hv
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · exact Set.mem_Ioo.mp (hbound ⟨i, hi⟩)
  · have hlt : (⟨i, lt_trans hij hj⟩ : Fin (Parisi.Spatial.depth d)) < ⟨j, hj⟩ :=
      Fin.mk_lt_mk.mpr hij
    exact hmono hlt

public theorem AKCoordinate : Parisi.AKCoordinateStatement := by
  unfold Parisi.AKCoordinateStatement
  intro d L a hv _hmeas hcap hcoup
  obtain ⟨Ψ, hΨ, hgood⟩ := hcoup
  have hcexp := akB_cascadeExponents d hv

  have hA : ∀ᵐ q ∂(OAI.IsingPerceptron.cascadeCoordinateLaw (Parisi.Spatial.depth d)
      (Parisi.akB d) (fun _ => Parisi.akStepRef a)),
      ∀ σ : Parisi.Spin (Parisi.Torus d L),
        Integrable (fun s => Real.exp (OAI.IsingPerceptron.cascadeCoordinateEnergy
          (Parisi.Spatial.depth d) (fun _ : Parisi.Spin (Parisi.Torus d L) => (0 : ℝ)) q s))
          (OAI.IsingPerceptron.labeledSpinReference (Parisi.Spatial.depth d)
            (Measure.dirac σ) q.1) := by
    rw [ae_all_iff]
    intro σ
    exact OAI.IsingPerceptron.cascadeCoordinate_exp_integrable (Parisi.Spatial.depth d)
      (Parisi.akB d) hcexp (fun _ => Parisi.akStepRef a) (Measure.dirac σ)
      (fun _ _ => expNorm_of_cap _ hcap) (fun _ => 0)

  have hB := hΨ.quasiMeasurePreserving.ae hA
  filter_upwards [hB, hgood] with p hBp hgp
  obtain ⟨htag, hEq⟩ := hgp
  intro σ

  have h1 : Integrable (fun s => Real.exp (OAI.IsingPerceptron.cascadeCoordinateEnergy
      (Parisi.Spatial.depth d) (fun _ : Parisi.Spin (Parisi.Torus d L) => (0 : ℝ)) (Ψ p) s))
      ((Measure.dirac σ).prod
        (OAI.IsingPerceptron.labeledLeafLaw (Parisi.Spatial.depth d) (Ψ p).1)) :=
    hBp σ
  have h2 := h1.prod_right_ae
  rw [ae_dirac_eq, Filter.eventually_pure] at h2

  have h4 := htag.integrable_comp_of_integrable h2
  have hfun : (fun α => Real.exp (Parisi.Spatial.twist a
      (Parisi.Spatial.leafField (Parisi.akRealize p) α) σ)) =
      (fun y => Real.exp (OAI.IsingPerceptron.cascadeCoordinateEnergy (Parisi.Spatial.depth d)
        (fun _ : Parisi.Spin (Parisi.Torus d L) => (0 : ℝ)) (Ψ p) (σ, y)))
        ∘ Parisi.akTag (Parisi.Spatial.depth d) := by
    funext α
    exact congrArg Real.exp (hEq σ α)
  rw [hfun]
  exact h4

end Parisi.AuxKernel.Proofs
