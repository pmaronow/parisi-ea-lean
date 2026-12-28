module
public import Parisi.FiniteRecursion.Statements.Experiment

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

variable {r n : ℕ}

def seen (a : Labels r n) (i : Fin r) : Finset (Branches (i.val + 1)) :=
  Finset.univ.image (fun j => child (a j) i)

abbrev Used (a : Labels r n) := Σ i : Fin r, ↥(seen a i)
abbrev Columns (a : Labels r n) := Option (Used a ⊕ Fin n)

def pick (a : Labels r n) (z : Marks r ℝ) (u : Used a) : ℝ := z u.1 u.2.val

def pack (a : Labels r n) (v : ℝ × Marks r ℝ × (Fin n → ℝ)) : Columns a → ℝ
  | none => v.1
  | some (.inl u) => pick a v.2.1 u
  | some (.inr j) => v.2.2 j

def row (p : Parameters) (q : Grid r) (a : Labels r n) (j : Fin n) : Columns a → ℝ
  | none => Real.sqrt (rootVar p q)
  | some (.inl u) =>
    if u.2.val = child (a j) u.1 then Real.sqrt (gaps p q u.1) else 0
  | some (.inr k) => if k = j then Real.sqrt (lastVar p q) else 0

def matrixRead (p : Parameters) (q : Grid r) (a : Labels r n)
    (z : Columns a → ℝ) (j : Fin n) : ℝ := ∑ k, row p q a j k * z k

def GapFactsStatement : Prop :=
  ∀ (p : Parameters) (r : ℕ) (q : Grid r), StrictMono q →
    0 ≤ rootVar p q ∧ 0 ≤ lastVar p q ∧ (∀ i, 0 ≤ gaps p q i) ∧
    (∑ i, gaps p q i) = p.t * ((q (Fin.last r)).val - (q 0).val)

def DepthStatement : Prop :=
  ∀ (r : ℕ) (q : Grid r), StrictMono q → ∀ α β : Branches r,
    depthValue q α β ∈ Icc (0 : ℝ) (q (Fin.last r)).val ∧
    depthValue q α α = (q (Fin.last r)).val ∧
    (signed (depthValue q α β)).val = depthValue q α β

def PickStatement : Prop :=
  ∀ (r n : ℕ) (a : Labels r n), Measurable (pick a) ∧
    (markLaw (normals r)).toMeasure.map (pick a) = (iid (Used a)).toMeasure

def PackStatement : Prop :=
  PickStatement → ∀ (r n : ℕ) (a : Labels r n), Measurable (pack a) ∧
    (gaussianInputs r n).toMeasure.map (pack a) = (iid (Columns a)).toMeasure

def ReadRowsStatement : Prop :=
  ∀ (p : Parameters) (r n : ℕ) (q : Grid r) (a : Labels r n), Measurable (matrixRead p q a) ∧
    ∀ v, matrixRead p q a (pack a v) = observation p q v.1 v.2.1 a v.2.2

def RowPairStatement : Prop :=
  GapFactsStatement → ∀ (p : Parameters) (r n : ℕ) (q : Grid r), StrictMono q →
    ∀ (a : Labels r n) (j k : Fin n),
      (∑ u, row p q a j u * row p q a k u) =
        p.t * depthValue q (a j) (a k) + if j = k then lastVar p q else 0

def CovarianceStatement : Prop :=
  DepthStatement → RowPairStatement → GapFactsStatement →
  ∀ (p : Parameters) (r n : ℕ) (q : Grid r), StrictMono q → ∀ (α : ℕ → Branches r)
    (j k : Fin n),
    (∑ u, row p q (leading n α) j u * row p q (leading n α) k u) =
      p.t * (leafArray q α j.val k.val).val

def FrozenStatement : Prop :=
  ∀ (p : Parameters) (r n : ℕ) (q : Grid r), StrictMono q →
    ∀ α : ℕ → Branches r,
      blockKernel p n (leafArray q α) = frozen p q (leading n α)

end Parisi.FiniteRecursion
