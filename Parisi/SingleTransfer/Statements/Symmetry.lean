module
public import Parisi.SingleTransfer.Statements.Endpoints

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Local Contracts Parisi.ST

namespace ST
variable {d : Dim} {L : Side}

def shiftCol (a : Torus d L) : Col d L → Col d L
  | .inl x => .inl (a+x)
  | .inr e => .inr ⟨e.val.map (a + ·), fun h =>
      e.property ((Sym2.isDiag_map (add_right_injective a)).mp h)⟩

def shiftW (a : Torus d L) (w : W d L) : W d L := w ∘ shiftCol a
def shiftX (a : Torus d L) (σ : X d L) : X d L := fun x => σ (a+x)
def shiftV (a : Torus d L) (v : Vec d L) : Vec d L := fun x => v (a+x)

def FreeOn (Z : Finset (Col d L)) : Prop :=
  ∀ i ∈ Z, Function.Injective (fun a : Torus d L => shiftCol a i)

def Signed {I : Type} (R : (I → ℝ) → I → ℝ) : Prop :=
  ∃ (π : Equiv.Perm I) (ε : I → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ z i, R z i = ε i * z (π i)

def Preserves {I : Type} (R : (I → ℝ) → I → ℝ) : Prop :=
  MeasurePreserving R (iid I).toMeasure (iid I).toMeasure ∧ MeasurableEmbedding R

def jointMap (R : W d L → W d L) (U : Vec d L → Vec d L)
    (z : Inputs d L → ℝ) : Inputs d L → ℝ :=
  Sum.elim (R (noisePart z)) fun j => U (pathPart z j.1) j.2

def Compatible (p : Parameters) (R : W d L → W d L) (U : Vec d L → Vec d L)
    (q : X d L → X d L) : Prop :=
  Signed R ∧ Signed U ∧ Function.Bijective q ∧
  (∀ w σ, profileEnergy p (torusK d L) (R w) (q σ) = profileEnergy p (torusK d L) w σ) ∧
  ∀ x σ, twist (fun _ => 1) (U x) (q σ) = twist (fun _ => 1) x σ

def PathSym (p : Parameters) (s : ℝ) (R : W d L → W d L)
    (U : Vec d L → Vec d L) (q : X d L → X d L) : Prop :=
  Preserves (jointMap R U) ∧ Function.Bijective q ∧
  ∀ z σ, pathLog p s (jointMap R U z) (q σ) = pathLog p s z σ

def GaugeInv (f : Obs d L) : Prop :=
  ∀ τ w σ, f (gaugeNoise τ w) (spinProduct τ σ) = f w σ

def GaugeJoint (G : Joint d L) : Prop :=
  ∀ τ z σ, G (jointMap (gaugeNoise τ) (signedVec τ) z) (spinProduct τ σ) = G z σ

def Stable (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ f : Obs d L, Measurable (Function.uncurry f) → Bdd f →
    (∀ τ, pathMean p s (liftObs (fun w σ => f (gaugeNoise τ w) (spinProduct τ σ))) =
      pathMean p s (liftObs f)) ∧
    ∀ a, pathMean p s (liftObs (fun w σ => f (shiftW a w) (shiftX a σ))) =
      pathMean p s (liftObs f)

end ST

def StShiftIndexStatement : Prop :=
  ∀ {d : Dim} {L : Side} (a : Torus d L), Function.Bijective (shiftCol a) ∧
    (∀ i, shiftCol (-a) (shiftCol a i) = i) ∧
    ∀ σ i, feature (shiftX a σ) i = feature σ (shiftCol a i)

def StFreeStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) {d : Dim} {L : Side} (Z : Finset (Col d L)),
    Active p Z → FreeOn Z

def StSignedLawStatement : Prop :=
  ∀ {I : Type} [Fintype I] {R : (I → ℝ) → I → ℝ}, ST.Signed R → Preserves R

def StJointSignedStatement : Prop :=
  ∀ {d : Dim} {L : Side} {R : W d L → W d L} {U : Vec d L → Vec d L},
    ST.Signed R → ST.Signed U → ST.Signed (jointMap R U)

def StGaugeActionStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (τ : X d L),
    Compatible p (gaugeNoise τ) (signedVec τ) (spinProduct τ)

def StTranslateActionStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) {d : Dim} {L : Side} (a : Torus d L),
    Function.Bijective (shiftCol a) →
    (∀ σ i, feature (shiftX a σ) i = feature σ (shiftCol a i)) →
    Compatible p (shiftW a) (shiftV a) (shiftX a)

def StBackwardStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} {R : W d L → W d L}
    {U : Vec d L → Vec d L} {q : X d L → X d L}, Compatible p R U q → Preserves U →
    ∀ w s j x, backward (profileEnergy p (torusK d L) (R w)) s j (U x) =
      backward (profileEnergy p (torusK d L) w) s j x

def StPathLogStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} {R : W d L → W d L}
    {U : Vec d L → Vec d L} {q : X d L → X d L}, Compatible p R U q →
    (∀ w s j x, backward (profileEnergy p (torusK d L) (R w)) s j (U x) =
      backward (profileEnergy p (torusK d L) w) s j x) →
    ∀ s z σ, pathLog p s (jointMap R U z) (q σ) = pathLog p s z σ

def StPathSymStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} {R : W d L → W d L}
    {U : Vec d L → Vec d L} {q : X d L → X d L}, Compatible p R U q →
    ∀ s, PathSym p s R U q

def StMoveMeanStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side}, pathFacts p d L →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ {R : W d L → W d L} {U : Vec d L → Vec d L}
      {q : X d L → X d L}, PathSym p s R U q →
      ∀ f : Obs d L, Measurable (Function.uncurry f) → Bdd f →
        pathMean p s (liftObs (fun w σ => f (R w) (q σ))) = pathMean p s (liftObs f)

def StStableStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
    pathFacts p d L → Stable p d L

end Parisi
