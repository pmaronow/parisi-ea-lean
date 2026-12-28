module
public import Parisi.PinCoefficients.Statements.Base

@[expose] public section
noncomputable section
open scoped Classical
namespace Parisi
namespace PC

variable {ι : Type} [Fintype ι]

def weight (j v : ℕ) : ℝ := (-1:ℝ) ^ (j-v) * (j.choose v : ℝ)

def grid (α : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun x => Finset.range (α x + 1))

def point (ν : ι → ℕ) : ι → ℝ := fun x => 1 + (ν x : ℝ)

def diff (α : ι → ℕ) (f : (ι → ℝ) → ℝ) : ℝ :=
  ∑ ν ∈ grid α, (∏ x, weight (α x) (ν x)) * f (point ν)

def mgf (p : Parameters) (β : ι → ℕ) : ℝ :=
  Real.exp (2 * p.γ * (∑ x, (β x : ℝ)^2))

def poly (p : Parameters) (d : Dim) (q : ℕ) (c : (ι → ℕ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ β ∈ box ι q, tau d ^ (∑ x, β x) * mono β y * mgf p β * c β

end PC
open PC

def PCOneDiffStatement : Prop :=
  ∀ j m : ℕ, m ≤ j →
    (∑ v ∈ Finset.range (j+1), weight j v * (1+(v:ℝ))^m) =
      if m = j then (j.factorial:ℝ) else 0

def PCTensorStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (α β : ι → ℕ),
    diff α (mono β) =
      ∏ x, ∑ v ∈ Finset.range (α x+1), weight (α x) v * (1+(v:ℝ))^(β x)

def PCMassStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (α : ι → ℕ),
    (∑ ν ∈ grid α, |∏ x, weight (α x) (ν x)|) = 2 ^ (∑ x, α x)

def PCBoxStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (α : ι → ℕ) (b : ℕ), (∑ x, α x) ≤ b →
    α ∈ box ι (∑ x, α x) ∧
    (∀ ν ∈ grid α, ∀ x, 1 ≤ point ν x ∧ point ν x ≤ (b:ℝ)+1) ∧
    ∀ β ∈ box ι (∑ x, α x), β ≠ α → ∃ x, β x < α x

def PCSelectorStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (α : ι → ℕ),
    (∑ ν ∈ grid α, |∏ x, weight (α x) (ν x)|) = 2 ^ (∑ x, α x) ∧
    ∀ β ∈ box ι (∑ x, α x),
      diff α (mono β) = if β = α then ∏ x, ((α x).factorial:ℝ) else 0

def PCActionStatement : Prop :=
  PCOneDiffStatement → PCTensorStatement → PCBoxStatement →
    ∀ (ι : Type) [Fintype ι] (α : ι → ℕ), ∀ β ∈ box ι (∑ x, α x),
      diff α (mono β) = if β = α then ∏ x, ((α x).factorial:ℝ) else 0

def PCIsolateStatement : Prop :=
  PCSelectorStatement → PCBoxStatement →
    ∀ (ι : Type) [Fintype ι] (p : Parameters) (d : Dim) (α : ι → ℕ)
      (u v : (ι → ℕ) → ℝ),
      let q := ∑ x, α x
      diff α (fun y => poly p d q u y - poly p d q v y) =
        tau d ^ q * mgf p α * (u α - v α) * ∏ x, ((α x).factorial:ℝ)

def PCDiffNormStatement : Prop :=
  PCMassStatement → ∀ (ι : Type) [Fintype ι] (α : ι → ℕ) (f : (ι → ℝ) → ℝ) (E : ℝ),
    (∀ ν ∈ grid α, |f (point ν)| ≤ E) → |diff α f| ≤ 2 ^ (∑ x, α x) * E

def PCDivisorStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : Parameters) (d : Dim) (α : ι → ℕ) (r : ℝ),
    tau d ^ (∑ x, α x) * |r| ≤
      |tau d ^ (∑ x, α x) * mgf p α * r * ∏ x, ((α x).factorial:ℝ)|

def PCDifferenceBoundStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : Parameters) (d : Dim) (α : ι → ℕ)
    (b : ℕ) (u v : (ι → ℕ) → ℝ) (E : ℝ),
    let q := ∑ x, α x
    q ≤ b →
    (∀ y : ι → ℝ, (∀ x, 1 ≤ y x ∧ y x ≤ (b:ℝ)+1) →
      |poly p d q u y - poly p d q v y| ≤ E) →
    tau d ^ q * |u α - v α| ≤ 2 ^ q * E

end Parisi
