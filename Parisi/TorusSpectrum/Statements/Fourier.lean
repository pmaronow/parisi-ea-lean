module
public import Parisi.Spatial.Spectrum
public import Parisi.Core.Limits

@[expose] public section
noncomputable section
namespace Parisi
open Spatial
open scoped ComplexConjugate

def TSWaveStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : Torus d L),
    wave k 0 = 1 ∧ wave 0 k = 1 ∧
    (∀ x, wave (-k) x = conj (wave k x)) ∧
    (∀ x, wave k (-x) = conj (wave k x)) ∧
    ∀ x y, wave k (x - y) = wave k x * wave k (-y)

def TSInversionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L) (x : Torus d L),
    (v x : ℂ) = ∑ k, ft v k * wave k x

def TSSynthesisStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L) (g : Torus d L → ℂ),
    (∀ x, (v x : ℂ) = ∑ k, g k * wave k x) → ft v = g

def TSParsevalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L),
    ∑ k, ‖ft v k‖ ^ 2 = mean (fun x => v x ^ 2)

def TSShiftStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L) (k s : Torus d L),
    ft (fun x => v (x + s)) k = wave k s * ft v k

def TSBasicStatement : Prop :=
  TSWaveStatement ∧ TSInversionStatement ∧ TSSynthesisStatement ∧
  TSParsevalStatement ∧ TSShiftStatement

def TSAxesStatement : Prop :=
  ∀ (d : Dim) (L : Side) (π : Equiv.Perm (Axis d)) (b : Axis d → Bool)
      (k : Torus d L),
    lam (permuteAxes π b k) = lam k ∧
    ∀ x, wave (permuteAxes π b k) (permuteAxes π b x) = wave k x

def TSNegLamStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : Torus d L), lam (-k) = lam k

def TSLamStatement : Prop :=
  ∀ (d : Dim) (L : Side), lam (0 : Torus d L) = 1 ∧ ∀ k : Torus d L, |lam k| ≤ 1

def TSLamMeanStatement : Prop :=
  (∀ (L : Side) (a : ZMod L.val), |(ZMod.stdAddChar a).re| ≤ 1) → TSLamStatement

def TSFtSubStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v w : Vec d L) (k : Torus d L),
    ft (v - w) k = ft v k - ft w k

def TSDifferenceStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L) (k s : Torus d L),
    ft (diff s v) k = (1 - wave k s) * ft v k

def TSNeighborSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L), (neighbors x).val.card = 2 * d.val →
    ∀ v : Vec d L, (∑ y ∈ (neighbors x).val, v y) =
      ∑ i : Axis d, (v (x + axis i) + v (x - axis i))

def TSStencilStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L) (x : Torus d L),
    act (torusK d L) v x =
      (2 * (d.val : ℝ))⁻¹ * ∑ i : Axis d, (v (x + axis i) + v (x - axis i))

def TSKernelSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L),
    (∀ y, y ∈ (neighbors x).val ↔ torusDist x y = 1) →
    ∀ v : Vec d L, act (torusK d L) v x =
      (2 * (d.val : ℝ))⁻¹ * ∑ y ∈ (neighbors x).val, v y

def TSStencilFtStatement : Prop :=
  TSStencilStatement → ∀ (d : Dim) (L : Side) (v : Vec d L) (k : Torus d L),
    ft (act (torusK d L) v) k = (2 * (d.val : ℂ))⁻¹ *
      ∑ i : Axis d, (ft (fun x => v (x + axis i)) k + ft (fun x => v (x + -axis i)) k)

def TSAxisPhaseStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : Torus d L) (i : Axis d),
    wave k (axis i) = ZMod.stdAddChar (k i)

def TSLamPhaseStatement : Prop :=
  TSWaveStatement → TSAxisPhaseStatement →
    ∀ (d : Dim) (L : Side) (k : Torus d L),
    (2 * (d.val : ℂ))⁻¹ * (∑ i : Axis d, (wave k (axis i) + wave k (-axis i))) = lam k

def TSWalkStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L) (k : Torus d L),
    ft (act (torusK d L) v) k = (lam k : ℂ) * ft v k

def TSFourierStatement : Prop :=
  TSWaveStatement ∧ TSInversionStatement ∧ TSSynthesisStatement ∧ TSParsevalStatement ∧
  TSFtSubStatement ∧ TSNegLamStatement ∧ TSLamStatement ∧ TSWalkStatement ∧ TSDifferenceStatement

end Parisi
