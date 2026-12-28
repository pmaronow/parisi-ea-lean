module
public import Parisi.Local.Profile

@[expose] public section
noncomputable section
namespace Parisi
open Local

def permCross {V : Type} [Fintype V] (K Q : Profile V) (x y : V) : ℝ :=
  ∑ j, K x j * Q y j

def permRemainder {V : Type} [Fintype V] (K Q : Profile V) (x : V) : ℝ :=
  ∑ y, K x y ^ 2 * (1 - Q x y)

def PermEndpointStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    ValidProfile K → (∀ i j, pairQ p K i j = pairQ p K j i) →
    (∀ i, pairQ p K i i = 1) → ∀ x y,
      transposition p K x y =
        permCross K (pairQ p K) x x + permCross K (pairQ p K) y y -
        permCross K (pairQ p K) x y - permCross K (pairQ p K) y x +
        2 * K x y * (1 - pairQ p K x y)

def PermTraceFoldStatement : Prop :=
  ∀ (V : Type) [Fintype V] (K Q B D : Profile V),
    (∀ i j, K i j = K j i) →
    (∀ x y, D x y = B x x + B y y - B x y - B y x + 2 * K x y * (1 - Q x y)) →
    (∑ x, ∑ y, K x y * D x y) =
      2 * ∑ x, ∑ y, (K x y * B x x - K x y * B x y + K x y ^ 2 * (1 - Q x y))

def PermTraceRowStatement : Prop :=
  ∀ (V : Type) [Fintype V] (K Q : Profile V) (x : V),
    (∑ y, (K x y * permCross K Q x x - K x y * permCross K Q x y +
      K x y ^ 2 * (1 - Q x y))) =
    row K x * permCross K Q x x - (∑ y, ∑ j, K x y * K x j * Q y j) +
      permRemainder K Q x

def PermTraceCoreStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V),
    ValidProfile K → (∀ i j, pairQ p K i j = pairQ p K j i) →
    (∀ i, pairQ p K i i = 1) → (∀ x y, x ≠ y → 0 ≤ transposition p K x y) →
    mean (fun i => ∑ j, ∑ k, K i j * K i k * pairQ p K j k) ≤
      mean (fun i => row K i * permCross K (pairQ p K) i i) +
      mean (permRemainder K (pairQ p K))

def PermDiagonalStatement : Prop :=
  ∀ (V : Type) [Fintype V] (K Q : Profile V), ValidProfile K →
    (∀ i j, 0 ≤ Q i j ∧ Q i j ≤ 1) →
    ∀ i, 0 ≤ permCross K Q i i ∧ permCross K Q i i ≤ row K i

def PermThinStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (K Q : Profile V),
    (∀ i j, 0 ≤ Q i j) → mean (permRemainder K Q) ≤ thin K

def PermMeanAbsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (a : V → ℝ),
    mean (fun i => |a i|) ≤ Real.sqrt (mean fun i => a i ^ 2)

def PermRowCostStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (K : Profile V) (C : Radius) (d : V → ℝ),
    (∀ i, 0 ≤ d i ∧ d i ≤ C.val) →
    mean (fun i => |row K i - 1|) ≤ Real.sqrt (defect K) →
    mean (fun i => row K i * d i) ≤ mean d + C.val * Real.sqrt (defect K)

def PermTraceReductionStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (K : Profile V) (C : Radius), ValidProfile K → (∀ i, row K i ≤ C.val) →
    (∀ i j, pairQ p K i j = pairQ p K j i) → (∀ i, pairQ p K i i = 1) →
    (∀ i j, 0 ≤ pairQ p K i j ∧ pairQ p K i j ≤ 1) →
    first p K = mean (fun i => ∑ j, K i j * pairQ p K i j) →
    second p K = mean (fun i => ∑ j, ∑ k, K i j * K i k * pairQ p K j k) →
    (∀ x y, x ≠ y → 0 ≤ transposition p K x y) →
    second p K ≤ first p K + C.val * Real.sqrt (defect K) + thin K

end Parisi
