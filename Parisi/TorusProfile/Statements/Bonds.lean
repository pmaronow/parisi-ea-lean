module
public import Parisi.Core.Limits

@[expose] public section
noncomputable section
namespace Parisi

abbrev TPBonds (d : Dim) (L : Side) := Torus d L × Axis d → Edge (Torus d L)

def TPNeighbors (d : Dim) (L : Side) : Prop :=
  ∀ x y : Torus d L, y ∈ (neighbors x).val ↔ torusDist x y = 1

def TPOriented {d : Dim} {L : Side} (b : TPBonds d L) : Prop :=
  ∀ q, (b q).val = Sym2.mk q.1 (q.1 + axis q.2)

structure TPBondFacts {d : Dim} {L : Side} (b : TPBonds d L) : Prop where
  oriented : TPOriented b
  injective : Function.Injective b
  entry : ∀ q, edgeEntry (torusK d L) (b q) = (2 * (d.val : ℝ))⁻¹
  outside : ∀ e ∉ Set.range b, edgeEntry (torusK d L) e = 0

def tpValidFromGraphStatement : Prop :=
  ∀ (d : Dim) (L : Side), GraphDistance (torusDist (d := d) (L := L)) →
    ValidProfile (torusK d L)

def tpLiftAxesStatement : Prop :=
  ∀ (d : Dim) (L : Side), GraphDistance (torusDist (d := d) (L := L)) →
    TPNeighbors d L → ∃ b : TPBonds d L, TPOriented b

def tpStepEntryStatement : Prop :=
  ∀ (d : Dim) (L : Side) (b : TPBonds d L), ValidProfile (torusK d L) →
    TPNeighbors d L → TPOriented b →
    ∀ q, edgeEntry (torusK d L) (b q) = (2 * (d.val : ℝ))⁻¹

def tpCoverStepsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (b : TPBonds d L), TPOriented b →
    ∀ x y : Torus d L, y ∈ (neighbors x).val →
      ∃ q, (b q).val = Sym2.mk x y

def tpOutsideStatement : Prop :=
  ∀ (d : Dim) (L : Side) (b : TPBonds d L), ValidProfile (torusK d L) →
    TPNeighbors d L →
    (∀ x y : Torus d L, y ∈ (neighbors x).val → ∃ q, (b q).val = Sym2.mk x y) →
    ∀ e ∉ Set.range b, edgeEntry (torusK d L) e = 0

def tpValidStatement : Prop :=
  ∀ d L, ValidProfile (torusK d L)

def tpBondsStatement : Prop :=
  ∀ (d : Dim) (L : Side), ∃ b : TPBonds d L, TPBondFacts b ∧
    (Finset.univ.image b).card = L.val ^ d.val * d.val

end Parisi
