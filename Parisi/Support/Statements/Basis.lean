module
public import Parisi.Support.Statements.Atom
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Topology
namespace Parisi
open Parisi.Main

def supportInterval (b : ℚ × ℚ) : Set Signed :=
  Subtype.val ⁻¹' Set.Ioo (b.1 : ℝ) (b.2 : ℝ)

def SupportNeighborhoodStatement : Prop :=
  ∀ x : Signed, (𝓝 x).HasBasis (fun b => x ∈ supportInterval b) supportInterval

def SupportIntervalTestStatement : Prop :=
  ∀ b : ℚ × ℚ, ∃ f : C(Signed, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    Function.support (fun x => f x) = supportInterval b

def SupportIntervalMassStatement : Prop :=
  ∀ b : ℚ × ℚ, ∃ f : C(Signed, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    ∀ G : Law Signed, 0 < supportValue f G ↔ 0 < G.toMeasure (supportInterval b)

def SupportFromIntervalsStatement : Prop :=
  ∀ G H : Law Signed,
    (∀ b, 0 < G.toMeasure (supportInterval b) ↔ 0 < H.toMeasure (supportInterval b)) →
    G.toMeasure.support = H.toMeasure.support

def SupportBasisStatement : Prop :=
  ∀ (ν : OrderLaw) (Q : Law (Law Signed)),
    (∀ f : C(Signed, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ᵐ G ∂Q.toMeasure, 0 < supportValue f G ↔ 0 < supportValue f (onSigned ν)) →
    QSupport ν Q

end Parisi
