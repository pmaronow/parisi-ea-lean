module
public import Parisi.Local.Profile

@[expose] public section
open MeasureTheory Filter Topology
namespace Parisi
open Local

def plimBlockTestStatement : Prop :=
  ∀ (C : ℝ) (n : ℕ) (F : C(Block C n, ℝ)),
    Continuous (fun R : Overlaps C => F (block n R)) ∧
    ∀ P : Law (Overlaps C), Integrable (fun R => F (block n R)) P.toMeasure

def plimLawTestStatement : Prop :=
  ∀ (C : ℝ) (n : ℕ) (F : C(Block C n, ℝ)), Continuous (lawTest F)

def plimPairPointStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (Y : Law OrderLaw),
    (∀ᵐ ν ∂Y.toMeasure, ν = parisiMeasure p) →
    ∀ f : C(Law (Overlaps C.val) × Law (Overlaps C.val), ℝ),
      Integrable (fun ν => f (enclosed C ν, enclosed C ν)) Y.toMeasure ∧
      (∫ ν, f (enclosed C ν, enclosed C ν) ∂Y.toMeasure) =
        f (enclosed C (parisiMeasure p), enclosed C (parisiMeasure p))

def plimRestrictionStatement : Prop :=
  ∀ (C : Radius) (D : ℕ → System), regular C D →
    ∀ j : ℕ → ℕ, Tendsto j atTop atTop → regular C (D ∘ j)

def plimEmpiricalStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ f : C(Law (Overlaps C.val) × Law (Overlaps C.val), ℝ),
      Tendsto (fun k => mean (fun i => f (fullLaw p C (D k).K i, minusLaw p C (D k).K i)))
        atTop (𝓝 (f (enclosed C (parisiMeasure p), enclosed C (parisiMeasure p))))

def plimArrayStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ (n : ℕ) (_hn : 0 < n) (F : C(Block C.val n, ℝ)),
      Tendsto (fun k => mean (fun i =>
        |lawTest F (fullLaw p C (D k).K i) - lawTest F (enclosed C (parisiMeasure p))| +
        |lawTest F (minusLaw p C (D k).K i) - lawTest F (enclosed C (parisiMeasure p))|))
        atTop (𝓝 0)

end Parisi
