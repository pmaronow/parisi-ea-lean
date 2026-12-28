module
public import Parisi.Concentration.Statements.Milestones

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Parisi
open Local

def ConcLineDerivStatement : Prop :=
  ∀ (I : Type) [Fintype I] (U : (I → ℝ) → ℝ), ContDiff ℝ ∞ U →
    ∀ (x w : I → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => U (x + s • w)) (fderiv ℝ U (x + t • w) w) t ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ U (x + s • w) w) (secondDir U (x + t • w) w) t

def ConcSquareDerivStatement : Prop :=
  ∀ (I : Type) [Fintype I] (x w : I → ℝ) (t : ℝ),
    HasDerivAt (fun s : ℝ => sqNorm (x + s • w) / 2) (lin (x + t • w) w) t ∧
    HasDerivAt (fun s : ℝ => lin (x + s • w) w) (sqNorm w) t

def ConcChordStatement : Prop :=
  ∀ (I : Type) [Fintype I] (F : (I → ℝ) → ℝ),
    (∀ x w : I → ℝ, ConvexOn ℝ univ (fun s : ℝ => F (x + s • w))) →
    ConvexOn ℝ univ F

def ConcCurvatureStatement : Prop :=
  ∀ (I : Type) [Fintype I] (U : (I → ℝ) → ℝ), ContDiff ℝ ∞ U →
    (∀ x, curvature 1 U x) → ConvexOn ℝ univ (fun x => U x - sqNorm x / 2)

def ConcVolumeStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (e : I ≃ J),
    Continuous (concChange e) ∧ MeasurePreserving (concChange e) volume volume ∧
    ∀ x, sqNorm (concChange e x) = sqNorm x

def ConcDensityStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (e : I ≃ J),
    MeasurePreserving (concChange e) volume volume → Measurable (concChange e.symm) →
    ∀ (P : Law (I → ℝ)) (U : (I → ℝ) → ℝ), Continuous U → densityOn P univ U →
      densityOn (P.map (concChange e)) univ (U ∘ concChange e.symm)

def ConcNormalizeStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ), Continuous V →
    ConvexOn ℝ univ (fun z => V z - sqNorm z / 2) → densityOn Q univ V →
    concPrepared Q V

end Parisi
