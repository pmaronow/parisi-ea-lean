module
public import Parisi.SpectralMoments.Statements.Moments

@[expose] public section
namespace Parisi
open Spatial Contracts

def SmCovarianceStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System), auxFacts p d L →
    ∀ U : Torus d L → Torus d L, Function.Bijective U →
    (∀ x y, torusDist (U x) (U y) = torusDist x y) →
    ∀ F : Vec d L → ℝ, smEval p i (fun v => F (v ∘ U)) = smEval p i F

def SmActStatement : Prop :=
  ∀ (d : Dim) (L : Side) (M : Mat d L) (U : Torus d L → Torus d L),
    Function.Bijective U → (∀ x y, M (U x) (U y) = M x y) →
    ∀ v : Vec d L, act M (v ∘ U) = act M v ∘ U

def SmFTChangeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (U : Torus d L → Torus d L), Function.Bijective U →
    (∀ k x, wave (U k) (-(U x)) = wave k (-x)) →
    ∀ (v : Vec d L) (k : Torus d L), ft (v ∘ U) k = ft v (U k)

def SmKStatement : Prop :=
  ∀ (d : Dim) (L : Side) (U : Torus d L → Torus d L),
    Function.Bijective U → (∀ x y, torusDist (U x) (U y) = torusDist x y) →
    ∀ v : Vec d L, act (torusK d L) (v ∘ U) = act (torusK d L) v ∘ U

def SmShiftStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), SpectrumFacts d L →
    ∀ (s z : Torus d L) (v : Vec d L),
      act (high d L) (diff s (act (torusK d L) (v ∘ Equiv.addRight z))) 0 =
        act (high d L) (diff s (act (torusK d L) v)) z

def SmOriginStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System),
    SpectrumFacts d L → auxFacts p d L →
    g p d L i = normSq p i (highField (unit d L) 0 1)

def SmDensityStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System),
    auxFacts p d L → SmFinite p d L i →
    SmInvariant (density (d := d) (L := L) p i) ∧ ∀ k : Torus d L, 0 ≤ density p i k

def SmVolumeStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System),
    SpectrumFacts d L → auxFacts p d L → SmFinite p d L i → spectralFacts p d L i

end Parisi
