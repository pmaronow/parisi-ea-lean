module
public import Parisi.Spatial.Model
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Contracts Spatial MeasureTheory

abbrev SmPair (d : Dim) (L : Side) := Fin 2 → Spin (Torus d L)

variable {d : Dim} {L : Side}

def smPick (a b : ℕ) (σ : Config d L) : SmPair d L :=
  sampleAt σ (fun j : Fin 2 => if j = 0 then a else b)

def smOverlap (t : SmPair d L) : Vec d L := fun x => sign (t 0 x) * sign (t 1 x)

def smAtom (Q : Law (Config d L)) (t : SmPair d L) : ℝ :=
  Q.toMeasure.real ((smPick 0 1) ⁻¹' {t})

def SmFinite (p : Parameters) (d : Dim) (L : Side) (i : System) : Prop :=
  ∃ w : SmPair d L → ℝ, (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧
    ∀ a b : ℕ, a ≠ b → ∀ F : Vec d L → ℝ,
      expect p i ∅ (fun σ => F (u σ a b)) = ∑ t, w t * F (smOverlap t)

def SmPairMapStatement : Prop :=
  ReplicasStatement → ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L)))
    (a b : ℕ), a ≠ b →
    Measurable (smPick (d := d) (L := L) a b) ∧
    (replicas G).toMeasure.map (smPick a b) = (replicas G).toMeasure.map (smPick 0 1)

def SmPairEvalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (Q : Law (Config d L)) (a b : ℕ),
    Measurable (smPick (d := d) (L := L) a b) →
    Measurable (smPick (d := d) (L := L) 0 1) →
    Q.toMeasure.map (smPick a b) = Q.toMeasure.map (smPick 0 1) →
    ∀ F : Vec d L → ℝ,
      Measurable (fun σ : Config d L => F (u σ a b)) ∧
      Integrable (fun σ => F (u σ a b)) Q.toMeasure ∧
      (∫ σ, F (u σ a b) ∂Q.toMeasure) = ∑ t, smAtom Q t * F (smOverlap t)

def SmAtomStatement : Prop :=
  ∀ (d : Dim) (L : Side) (Q : Env d L → Law (Config d L)), Measurable Q →
    ∀ t, Measurable (fun ω => smAtom (Q ω) t) ∧
      Integrable (fun ω => smAtom (Q ω) t) (ambient d L)

def SmIntegrateStatement : Prop :=
  ∀ (Ω J : Type) [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω)
    (q : Ω → J → ℝ), (∀ t, Measurable (fun ω => q ω t) ∧ Integrable (fun ω => q ω t) μ) →
    ∀ f : J → ℝ,
      Measurable (fun ω => ∑ t, q ω t * f t) ∧
      Integrable (fun ω => ∑ t, q ω t * f t) μ ∧
      (∫ ω, ∑ t, q ω t * f t ∂μ) = ∑ t, (∫ ω, q ω t ∂μ) * f t

def SmLawStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
    auxFacts p d L → ∀ i : System, SmFinite p d L i

end Parisi
