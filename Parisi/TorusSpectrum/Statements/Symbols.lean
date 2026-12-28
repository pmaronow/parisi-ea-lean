module
public import Parisi.TorusSpectrum.Statements.Fourier

@[expose] public section
noncomputable section
namespace Parisi
open Spatial
open scoped ComplexConjugate

def TSMask {d : Dim} {L : Side} (M : Mat d L) (A : Finset (Torus d L)) : Prop :=
  ∀ (v : Vec d L) (k : Torus d L), ft (act M v) k = if k ∈ A then ft v k else 0

def TSSpatial {d : Dim} {L : Side} (M : Mat d L) : Prop :=
  (∀ x y, M x y = M y x) ∧
  (∀ x y z, M (x + z) (y + z) = M x y) ∧
  (∀ x y, M (-x) (-y) = M x y)

def TSPairStatement : Prop :=
  TSWaveStatement → TSNegLamStatement → ∀ (d : Dim) (L : Side) (z : Torus d L),
    conj (∑ k ∈ highModes d L, wave k z) = ∑ k ∈ highModes d L, wave k z

def TSHighKernelStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x y : Torus d L), (high d L x y : ℂ) =
    (∑ k ∈ highModes d L, wave k (x - y)) / (Fintype.card (Torus d L) : ℂ)

def TSHighExpansionStatement : Prop :=
  TSHighKernelStatement → TSWaveStatement →
    ∀ (d : Dim) (L : Side) (v : Vec d L) (x : Torus d L),
      (act (high d L) v x : ℂ) = ∑ k ∈ highModes d L, ft v k * wave k x

def TSHighSymbolStatement : Prop :=
  ∀ (d : Dim) (L : Side), TSMask (high d L) (highModes d L)

def TSLowActionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L),
    act (low d L) v = v - act (high d L) v

def TSCenterActionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L),
    act (centered d L) v = act (high d L) v - fun _ => mean v

def TSConstantStatement : Prop :=
  TSSynthesisStatement → TSWaveStatement →
    ∀ (d : Dim) (L : Side) (r : ℝ) (k : Torus d L),
      ft (fun _ => r) k = if k = 0 then (r : ℂ) else 0

def TSAtZeroStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L), ft v 0 = (mean v : ℂ)

def TSLowSymbolStatement : Prop :=
  ∀ (d : Dim) (L : Side), TSMask (low d L) (highModes d L)ᶜ

def TSZeroHighStatement : Prop :=
  ∀ (d : Dim) (L : Side), eta d < 1 / 2 → (0 : Torus d L) ∈ highModes d L

def TSCenterSymbolStatement : Prop :=
  ∀ (d : Dim) (L : Side), (0 : Torus d L) ∈ highModes d L →
    TSMask (centered d L) ((highModes d L).erase 0)

def TSHighSpatialStatement : Prop :=
  TSWaveStatement → ∀ (d : Dim) (L : Side), TSSpatial (high d L)

def TSOtherSpatialStatement : Prop :=
  ∀ (d : Dim) (L : Side), TSSpatial (high d L) →
    TSSpatial (low d L) ∧ TSSpatial (centered d L)

def TSDiagonalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L), high d L x x = rho d L

def TSInjectiveStatement : Prop :=
  ∀ (d : Dim) (L : Side), Function.Injective (ft (d := d) (L := L))

def TSCenterRowsStatement : Prop :=
  ∀ (d : Dim) (L : Side), (0 : Torus d L) ∈ highModes d L →
    ∀ x, ∑ y, centered d L x y = 0

def TSSymbolsStatement : Prop :=
  TSInjectiveStatement ∧ TSHighSymbolStatement ∧ TSLowSymbolStatement ∧
  TSCenterSymbolStatement ∧ TSZeroHighStatement ∧ TSDiagonalStatement ∧
  TSCenterRowsStatement ∧ ∀ (d : Dim) (L : Side), TSSpatial (high d L) ∧
    TSSpatial (low d L) ∧ TSSpatial (centered d L)

end Parisi
