module
public import Parisi.PeriodicApproximation.Statements.Cylinders
import all Parisi.Vendor.Spin.SpinGlassOrder.StateSampling

namespace Parisi.PeriodicApproximation.Proofs

open MeasureTheory

private theorem paPiEval_eq_stateReplicaExpectation {d : Dim} {n : ℕ}
    (F : C(Fin n → Spin (Lattice d), ℝ)) (G : Law (Spin (Lattice d))) :
    paPiEval F G = SpinGlass.stateReplicaExpectation (d := d.val) (k := n) G ⇑F := rfl

private theorem paPiEval_continuous {d : Dim} {n : ℕ} (W : Finset (Lattice d))
    (F : C(Fin n → Spin (Lattice d), ℝ))
    (hF : ∀ σ τ, (∀ i x, x ∈ W → σ i x = τ i x) → F σ = F τ) :
    Continuous (paPiEval F) := by
  have hR : SpinGlass.IsReplicaCylinder (k := n) (d := d.val) (⇑F) := ⟨W, hF⟩
  exact SpinGlass.continuous_stateReplicaExpectation (d := d.val) (k := n) (f := ⇑F) hR

public theorem PaCylinderContinuous : Parisi.PaCylinderContinuousStatement := by
  intro hw d n W F hF
  have hBorel : BorelSpace (Law (Spin (Lattice d))) := (hw.1 (Spin (Lattice d))).1
  have : BorelSpace (Law (Spin (Lattice d))) := hBorel
  have hC : Continuous (paPiEval F) := paPiEval_continuous W F hF
  have hI : ∀ G : Law (Spin (Lattice d)),
      Integrable F (Measure.pi (fun _ : Fin n => G.toMeasure)) := fun G =>
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hC, hC.measurable, hI, fun Q => ?_⟩
  exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Parisi.PeriodicApproximation.Proofs
