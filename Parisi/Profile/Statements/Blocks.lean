module
public import Parisi.Profile.Statements.Kernels

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts Cascade

def profileCoeff {V : Type} (p : Parameters) (K : Profile V) (i : V)
    (τ : Spin (Outside i)) (j : Outside i) : ℝ :=
  Real.sqrt (p.t * K i j.val) * sign (τ j)

def profileIncidentLinStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V)
    (g : Outside i → ℝ) (τ : Spin (Outside i)),
    incident p K i g τ = lin (profileCoeff p K i τ) g

def profileCoeffGramStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K → ∀ (σ : ℕ → Spin (Outside i)) (a b : ℕ),
    (∑ j, profileCoeff p K i (σ a) j * profileCoeff p K i (σ b) j) =
      p.t * weighted (fun j : Outside i => K i j.val) σ a b

def profileNormalBlockStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (i : V) (C : Radius), ValidProfile K → row K i ≤ C.val →
    ∀ (n : ℕ) (σ : ℕ → Spin (Outside i)),
    profileNormalKernel p C n (profileArray C (fun j : Outside i => K i j.val) σ) =
      (iid (Outside i)).toMeasure.map (fun g => profileReplicaBlock p K i n (σ,g))

def profileLeftBindStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (i : V) (C : Radius) (n : ℕ),
    (minusLaw p C K i).toMeasure.bind (profileNormalKernel p C n) =
    ((iid (Features (Outside i))).toMeasure.bind (profileCavityRep p K i)).bind
      (fun σ => profileNormalKernel p C n (profileArray C (fun j : Outside i => K i j.val) σ))

def profileGaussianBlocksStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (i : V) (C : Radius), ValidProfile K → row K i ≤ C.val →
    GaussianBlocks p (minusLaw p C K i) (profileMix p K i)

def profileCoshImageStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (i : V) (h : ℝ) (e : ProfileEnv i),
    Integrable (fun y => 2 * Real.cosh (h + y)) (profileNu p K i e).toMeasure ∧
    coshMean h (profileNu p K i e) = profileCosh p K i h e

def profileMixLogStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (i : V) (h : ℝ), Measurable (profileNu p K i) →
    (∀ e, coshMean h (profileNu p K i e) = profileCosh p K i h e) →
    Integrable (fun ν => Real.log (coshMean h ν)) (profileMix p K i).toMeasure →
    Integrable (fun e => Real.log (profileCosh p K i h e)) (profileEnvMeasure i) ∧
    (∫ ν, Real.log (coshMean h ν) ∂(profileMix p K i).toMeasure) = siteI p K i h

def profileEvaluationStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (i : V) (C : Radius), ValidProfile K → row K i ≤ C.val → ∀ h,
    siteI p K i h = cavityI p (minusLaw p C K i) h ∧
    Real.log (2 * Real.cosh h) ≤ siteI p K i h ∧
    Integrable (fun e => Real.log (profileCosh p K i h e)) (profileEnvMeasure i)

end Parisi
