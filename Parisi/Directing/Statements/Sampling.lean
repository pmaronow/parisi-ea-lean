module
public import Parisi.Directing.Statements.Fixed

@[expose] public section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Parisi
open Contracts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def dirInner (p : E × E) : Signed := signed ⟪p.1, p.2⟫

def dirArray (v : ℕ → E) (i j : ℕ) : ℝ := if i = j then 1 else ⟪v i, v j⟫

def dirForget (R : Arr) (i j : ℕ) : ℝ := (R i j).val

def dirKernel [MeasurableSpace E] (G : Law E) : Measure (ℕ → ℕ → ℝ) :=
  (replicas G).toMeasure.map dirArray

def dirRealTest (f : Fin n → C(Signed, ℝ)) (z : ℕ → ℕ → ℝ) : ℝ :=
  ∏ j, f j (signed (z (2*j.val) (2*j.val+1)))

def DirCoordinatesStatement : Prop :=
  Measurable signed ∧ Measurable dirForget ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
      [MeasurableSpace E] [BorelSpace E],
      Measurable (dirInner (E := E)) ∧ Measurable (dirArray (E := E))

def DirSamplingStatement : Prop :=
  ReplicasStatement →
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E],
    Measurable (dirPairLaw (X := E) dirInner) ∧ Measurable (dirKernel (E := E))

def DirBindStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : X → Measure Y), Measurable K →
    ∀ (F : Y → ℝ), Integrable F (μ.bind K) →
      Integrable (fun x => ∫ y, F y ∂K x) μ ∧
      (∫ y, F y ∂μ.bind K) = ∫ x, ∫ y, F y ∂K x ∂μ

def DirRealTestStatement : Prop :=
  ∀ (n : ℕ) (f : Fin n → C(Signed, ℝ)),
    Measurable (dirRealTest f) ∧
    ∀ (μ : Measure (ℕ → ℕ → ℝ)) [IsFiniteMeasure μ], Integrable (dirRealTest f) μ

def DirTestPullbackStatement : Prop :=
  ∀ (n : ℕ) (f : Fin n → C(Signed, ℝ)),
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℕ → E),
      dirRealTest f (dirArray v) = dirStream dirInner f v) ∧
    ∀ R : Arr, dirRealTest f (dirForget R) = ∏ j, f j (R (2*j.val) (2*j.val+1))

def DirMixedStatement : Prop :=
  ReplicasStatement →
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
      [MeasurableSpace E] [BorelSpace E] (P : Law Arr) (D : Law (Law E)),
    Represents P D → ∀ (n : ℕ) (f : Fin n → C(Signed, ℝ)),
      (∫ G, ∫ v, dirStream dirInner f v ∂(replicas G).toMeasure ∂D.toMeasure) =
        ∫ R, ∏ j, f j (R (2*j.val) (2*j.val+1)) ∂P.toMeasure

end Parisi
