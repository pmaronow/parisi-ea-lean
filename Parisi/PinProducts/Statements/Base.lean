module
public import Parisi.Spatial.Transfer

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical

namespace Parisi.PP
open Spatial

inductive Tag
  | stay
  | split
  | mark
  | idle
  deriving DecidableEq

def v (p : Parameters) (d : Dim) : ℝ := p.t / (2 * (d.val : ℝ))

def intercept : Tag → ℝ
  | .stay | .idle => 1
  | .split | .mark => 0

def scaled (v₀ : ℝ) : Tag → ℝ
  | .stay => 1 / 4
  | .split => -Real.exp (-8 * v₀) / 4
  | .mark => -1 / 2
  | .idle => 0

def factor (p : Parameters) (d : Dim) (w : Tag) (x : ℝ) : ℝ :=
  intercept w + scaled (v p d) w / v p d * (Real.sqrt (v p d) * x)

def response (p : Parameters) (d : Dim) (w : Tag) (a : ℝ) : ℝ :=
  (intercept w + scaled (v p d) w * a) * Real.exp (v p d * a ^ 2 / 2)

variable {I : Type} [Fintype I]

def cost (w : I → Tag) : ℕ := (Finset.univ.filter fun c => w c ≠ .idle).card

def weight (p : Parameters) (d : Dim) (w : I → Tag) (z : I → ℝ) : ℝ :=
  ∏ c, factor p d (w c) (z c)

def tilt (p : Parameters) (d : Dim) (a z : I → ℝ) : ℝ :=
  ∏ c, Real.exp (a c * (Real.sqrt (v p d) * z c))

variable {d : Dim} {L : Side} {j k : ℕ}

def G (p : Parameters) (i : System) (B : Finset (Torus d L)) :
    Env d L → Law (Spin (Torus d L)) :=
  (auxSpin p (torusK d L) (amp d L i B)).conditionPlus B

def mass (g : Law (Spin (Torus d L))) (σ : Spin (Torus d L)) : ℝ :=
  g.toMeasure.real {σ}

def avg (g : Law (Spin (Torus d L))) (T : Finset (Torus d L)) : ℝ :=
  ∑ σ, mass g σ * character T σ

def test (B last : Finset (Torus d L)) (σ : Spin (Torus d L)) : ℝ :=
  if σ ∈ pinEvent B then character last σ else 0

def force (B A : Finset (Torus d L)) (σ : Spin (Torus d L)) : Spin (Torus d L) :=
  fun x => if x ∈ B then (if x ∈ A then false else true) else σ x

def delta (B A : Finset (Torus d L)) (σ : Spin (Torus d L))
    (c : Features (Torus d L)) : ℝ :=
  if c ∈ incident B then feature (force B A σ) c - feature (force B ∅ σ) c else 0

def slope (B : Finset (Torus d L)) (D : Fin j → Finset (Torus d L))
    (σ : Fin j → Spin (Torus d L)) (c : Features (Torus d L)) : ℝ :=
  ∑ l, delta B (D l) (σ l) c

def total (D : Fin j → Finset (Torus d L)) : Finset (Torus d L) :=
  Finset.univ.biUnion D

def Cover (U : Finset (Torus d L)) (D : Fin j → Finset (Torus d L)) : Prop :=
  (∀ l, (D l).Nonempty) ∧ (∀ l m, l ≠ m → Disjoint (D l) (D m)) ∧ total D = U

def Same (S : Fin k → Finset (Torus d L)) (D : Fin j → Finset (Torus d L)) : Prop :=
  ∃ e : Fin j ≃ Fin k, ∀ l, D l = S (e l)

end Parisi.PP
