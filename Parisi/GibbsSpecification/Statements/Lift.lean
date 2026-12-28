module
public import Parisi.GibbsSpecification.Statements.Projection
public import Parisi.Vendor.Volume.SpinGlassOrder.PeriodicDLR

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Contracts

def gsPhysicalLaw (p : Parameters) (d : Dim) (n : ℕ) : SpinGlass.JointLaw d.val :=
  ⟨SpinGlass.torusJointLaw (gsKs d n) p.t p.γ, inferInstance⟩

def GSSelectStatement : Prop :=
  GSProjectedLawStatement →
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d),
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ f : BoundedContinuousFunction (Joint d) ℝ,
        Tendsto (fun m => ∫ z, f z ∂((gsPhysicalLaw p d (j m)).map (gsProject p d)).toMeasure)
          atTop (𝓝 (∫ z, f z ∂P.val.toMeasure))

def GSExtractStatement : Prop :=
  GSAdmissibleStatement →
  ∀ (p : Parameters) (d : Dim) (j : ℕ → ℕ), StrictMono j →
    ∃ (k : ℕ → ℕ) (Q : SpinGlass.JointLaw d.val), StrictMono k ∧
      SpinGlass.TorusSubsequenceConverges (gsKs d) p.t p.γ (j ∘ k) Q

def GSAboveStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d), ∃ Q : SpinGlass.JointLaw d.val,
    SpinGlass.IsPeriodicLimit (gsK (gsLatticeStep d)) p.t p.γ Q ∧
    Q.map (gsProject p d) = P.val

def GSRecoverStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (Q : SpinGlass.JointLaw d.val),
    SpinGlass.IsPeriodicLimit (gsK (gsLatticeStep d)) p.t p.γ Q →
      (Q.map (gsProject p d)).map (gsInsert p d) = Q

def GSLiftStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d),
    SpinGlass.IsPeriodicLimit (gsK (gsLatticeStep d)) p.t p.γ (P.val.map (gsInsert p d))

end Parisi
