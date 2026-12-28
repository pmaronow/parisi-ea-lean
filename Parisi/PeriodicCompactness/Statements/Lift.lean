module
public import Parisi.PeriodicCompactness.Statements.Coordinates
public import Parisi.Vendor.Volume.SpinGlassOrder.TorusSpecification

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Contracts

def pcOutsideStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (e : SpinGlass.Bond (Torus d L)),
    e.val ∉ range (pcPair (pcTorusSteps d L)) →
    torusK d L 0 (e.val.out.2 - e.val.out.1) = 0

def pcZeroBondsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [AddCommGroup V] [Fintype V] (K : V → ℝ),
    ∀ᵐ ω ∂SpinGlass.disorderLaw K p.t p.γ, ∀ e : SpinGlass.Bond V,
      K (e.val.out.2 - e.val.out.1) = 0 → ω (.inl e) = 0

def pcDirected (d : Dim) (L : Side) (ω : SpinGlass.Disorder (Torus d L))
    (σ : Spin (Torus d L)) : ℝ :=
  ∑ x, (SpinGlass.fieldValue ω x * sign (σ x) +
    ∑ i : Axis d, SpinGlass.bondValue ω (pcPair (pcTorusSteps d L) (x, i)) *
      sign (σ x) * sign (σ (x + axis i)))

def pcReindexStatement : Prop :=
  ∀ (d : Dim) (L : Side), PcDirections (pcTorusSteps d L) (torusK d L 0) →
    ∀ ω : SpinGlass.Disorder (Torus d L),
      (∀ e : SpinGlass.Bond (Torus d L),
        e.val ∉ range (pcPair (pcTorusSteps d L)) → ω (.inl e) = 0) →
      SpinGlass.finiteExponent ω = pcDirected d L ω

def pcCancelStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (ω : SpinGlass.Disorder (Torus d L)),
    pcDirected d L ω = energy p (pcRead p (pcTorusSteps d L) ω)

def pcEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (n : ℕ),
    ∀ᵐ ω ∂SpinGlass.disorderLaw (pcB d (n+1)) p.t p.γ,
      SpinGlass.finiteExponent ω = energy p (pcRead p (pcTorusSteps d (pcSide n)) ω)

def pcFiniteStateStatement : Prop :=
  SpinKernelStatement → ∀ (V : Type) [Fintype V] [DecidableEq V] (ω : SpinGlass.Disorder V),
    SpinGlass.finiteGibbsState ω = boltzmann (SpinGlass.finiteExponent ω)

def pcSpinRepeatStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (n : ℕ),
    ∀ᵐ ω ∂SpinGlass.disorderLaw (pcB d (n+1)) p.t p.γ,
      SpinGlass.repeatedGibbs ω =
        (gibbs p (pcRead p (pcTorusSteps d (pcSide n)) ω)).map
          (fun σ => σ ∘ reduceSide (pcSide n))

def pcReadRepeatStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (n : ℕ) (ω : SpinGlass.Disorder (Torus d (pcSide n))),
    pcRead p (pcLatticeSteps d) (SpinGlass.repeatDisorder (d := d.val) (n := n+1) ω) =
      pcRead p (pcTorusSteps d (pcSide n)) ω ∘ reduceSide (pcSide n)

def pcProject (p : Parameters) (d : Dim) (z : SpinGlass.DisorderState d.val) : Joint d :=
  (pcRead p (pcLatticeSteps d) z.1, z.2)

def pcProjectRegularStatement : Prop :=
  ∀ (p : Parameters) (d : Dim), Continuous (pcProject p d) ∧ Measurable (pcProject p d)

def pcJointLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (n : ℕ),
    (SpinGlass.liftedTorusLaw (pcB d (n+1)) p.t p.γ).map (pcProject p d) =
      periodicLaw p d (pcSide n)

end Parisi
