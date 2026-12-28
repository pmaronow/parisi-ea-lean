module
public import Parisi.Core.Interface
public import Parisi.Vendor.Spin.SpinGlassOrder.Model

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Parisi

variable {d : Dim} {V : Type} [AddCommGroup V]

def gsLatticeStep (d : Dim) : Axis d → Lattice d := fun i => axis i

def gsTorusStep (d : Dim) (n : ℕ) : Axis d → SpinGlass.Torus d.val n := fun i => axis i

def gsSide (n : ℕ) (h : 0 < n) : Side := ⟨n + 2, by omega⟩

def gsSigned (e : Axis d → V) (a : Axis d × Bool) : V :=
  if a.2 then e a.1 else -e a.1

def gsK (e : Axis d → V) (z : V) : ℝ :=
  if z ∈ range (gsSigned e) then (2 * (d.val : ℝ))⁻¹ else 0

def gsPair (e : Axis d → V) (a : V × Axis d) : Sym2 V :=
  Sym2.mk a.1 (a.1 + e a.2)

def gsPad (p : Parameters) (e : Axis d → V) (ω : Disorder d V) : SpinGlass.Disorder V :=
  Sum.elim (fun b => Function.extend (gsPair e)
    (fun a => coupling p d * ω a.1 (some a.2)) (fun _ => 0) b.val) (fun x => ω x none)

def gsRead (p : Parameters) (e : Axis d → V) (w : SpinGlass.Disorder V) : Disorder d V :=
  fun x j => match j with
    | none => w (.inr x)
    | some i => SpinGlass.bondValue w (gsPair e (x,i)) / coupling p d

def gsProject (p : Parameters) (d : Dim) (z : SpinGlass.DisorderState d.val) : Joint d :=
  (gsRead p (gsLatticeStep d) z.1, z.2)

def gsInsert (p : Parameters) (d : Dim) (z : Joint d) : SpinGlass.DisorderState d.val :=
  (gsPad p (gsLatticeStep d) z.1, z.2)

def gsSparse (e : Axis d → V) (w : SpinGlass.Disorder V) : Prop :=
  ∀ b : SpinGlass.Bond V, b.val ∉ range (gsPair e) → w (.inl b) = 0

def gsDirections (e : Axis d → V) : Prop :=
  Function.Injective (gsSigned e) ∧ (∀ i, e i ≠ 0) ∧ Function.Injective (gsPair e)

def GSUnitsStatement : Prop :=
  ∀ d : Dim, Function.Injective (gsSigned (gsLatticeStep d)) ∧
    ∀ n : ℕ, 0 < n → Function.Injective (gsSigned (gsTorusStep d n))

def GSPairStatement : Prop :=
  ∀ (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V),
    Function.Injective (gsSigned e) → gsDirections e

def GSDirectionsStatement : Prop :=
  ∀ d : Dim, gsDirections (gsLatticeStep d) ∧
    ∀ n : ℕ, 0 < n → gsDirections (gsTorusStep d n)

def GSDisplacementStatement : Prop :=
  ∀ (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V) (x y : V),
    Sym2.mk x y ∈ range (gsPair e) ↔ y - x ∈ range (gsSigned e)

def GSCodecStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V),
    gsDirections e →
    (∀ ω, gsRead p e (gsPad p e ω) = ω) ∧
    (∀ w, gsSparse e w → gsPad p e (gsRead p e w) = w)

def GSMapsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V),
    gsDirections e →
    Continuous (gsRead p e) ∧ Measurable (gsRead p e) ∧ Measurable (gsPad p e)

def GSJointMapsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim), Continuous (gsProject p d) ∧
    Measurable (gsProject p d) ∧ Measurable (gsInsert p d)

def GSCoordinatesStatement : Prop :=
  GSDirectionsStatement ∧ GSDisplacementStatement ∧ GSCodecStatement ∧
    GSMapsStatement ∧ GSJointMapsStatement

end Parisi
