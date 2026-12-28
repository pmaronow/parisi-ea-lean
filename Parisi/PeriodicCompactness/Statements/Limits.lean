module
public import Parisi.PeriodicCompactness.Statements.Lift
public import Parisi.Vendor.Volume.SpinGlassOrder.Metastate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal
namespace Parisi
open Contracts

def pcSpacesStatement : Prop :=
  WeakLawsStatement → ∀ d : Dim, PolishSpace (SpinGlass.DisorderState d.val) ∧
    PolishSpace (Joint d) ∧ BorelSpace (Joint d)

def pcTight (p : Parameters) (d : Dim) : Prop :=
  IsTightMeasureSet (range (fun k => SpinGlass.torusJointLaw (pcB d k) p.t p.γ))

def pcContainmentStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (ε : ℝ≥0∞), 0 < ε →
    ∃ K : Set (Joint d), IsCompact K ∧ ∀ L : Side, (periodicLaw p d L).toMeasure Kᶜ ≤ ε

def pcTightAdapterStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) [BorelSpace (Joint d)],
    SpinGlass.IsAdmissible (pcK d) (pcB d) → Continuous (pcProject p d) →
    (∀ n : ℕ, (SpinGlass.liftedTorusLaw (pcB d (n+1)) p.t p.γ).map (pcProject p d) =
      periodicLaw p d (pcSide n)) →
    pcTight p d ∧ ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set (Joint d), IsCompact K ∧ ∀ L : Side, (periodicLaw p d L).toMeasure Kᶜ ≤ ε

def pcTightnessStatement : Prop :=
  (∀ (p : Parameters) (d : Dim), pcTight p d) ∧ pcContainmentStatement

def pcConverges (p : Parameters) (d : Dim) (u : ℕ → ℕ) (Q : SpinGlass.JointLaw d.val) :
    Prop :=
  Tendsto (fun m => SpinGlass.liftedTorusLaw (pcB d (u m + 1)) p.t p.γ) atTop (𝓝 Q)

def pcExtractStatement : Prop :=
  ∀ (p : Parameters) (d : Dim), pcTight p d →
    ∃ (u : ℕ → ℕ) (Q : SpinGlass.JointLaw d.val), StrictMono u ∧ pcConverges p d u Q

def pcRefineStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) [PolishSpace (SpinGlass.DisorderState d.val)],
    pcTight p d → ∀ u : ℕ → ℕ,
    ∃ (j : ℕ → ℕ) (Q : SpinGlass.JointLaw d.val), StrictMono j ∧ pcConverges p d (u ∘ j) Q

def pcDonorMarginalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim), SpinGlass.IsAdmissible (pcK d) (pcB d) →
    ∀ (u : ℕ → ℕ) (Q : SpinGlass.JointLaw d.val), StrictMono u → pcConverges p d u Q →
    Q.toMeasure.map Prod.fst = SpinGlass.disorderLaw (pcK d) p.t p.γ

def pcWeakSeq {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : ℕ → Law X) (P : Law X) : Prop := Tendsto F atTop (𝓝 P)

def pcWitnessStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) [BorelSpace (Joint d)] (P : Law (Joint d)),
    IsPeriodicLimit p d P ↔
      ∃ u : ℕ → ℕ, StrictMono u ∧
        pcWeakSeq (fun m => periodicLaw p d (pcSide (u m))) P

def pcProjectedLimitStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) [BorelSpace (Joint d)]
    (u : ℕ → ℕ) (Q : SpinGlass.JointLaw d.val), pcConverges p d u Q →
    pcWeakSeq (fun m => periodicLaw p d (pcSide (u m))) (Q.map (pcProject p d))

def pcLiftWitnessStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d),
    ∃ (u : ℕ → ℕ) (Q : SpinGlass.JointLaw d.val), StrictMono u ∧
      pcConverges p d u Q ∧ Q.map (pcProject p d) = P.val

def pcAllMarginalsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d), P.val.map Prod.fst = disorder p d (Lattice d)

end Parisi
