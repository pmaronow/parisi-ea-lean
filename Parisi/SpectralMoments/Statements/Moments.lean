module
public import Parisi.SpectralMoments.Statements.Angular
public import Parisi.SpectralMoments.Statements.Replicas

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def smMode (v : Vec d L) : Vec d L := fun k => ‖ft (act (torusK d L) v) k‖ ^ 2

def smEval (p : Parameters) (i : System) (F : Vec d L → ℝ) : ℝ :=
  expect p i ∅ (fun σ => F (u σ 0 1))

def SmMaskStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L →
    ∀ (A : Finset (Torus d L)) (c : Torus d L → ℂ) (v y : Vec d L),
      (∀ k, ft y k = if k ∈ A then c k * ft v k else 0) →
      mean (fun x => y x ^ 2) = ∑ k ∈ A, ‖c k‖ ^ 2 * ‖ft v k‖ ^ 2

def SmDeterministicStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L →
    ∀ (s : Torus d L) (v : Vec d L),
      mean (fun x => act (high d L) (diff s (act (torusK d L) v)) x ^ 2) =
        smEnergy (highModes d L) (smMode v) s ∧
      mean (fun x => diff s (act (torusK d L) v) x ^ 2) =
        smEnergy Finset.univ (smMode v) s

def SmSpatialMeanStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System), SmFinite p d L i →
    ∀ a b : ℕ, a ≠ b → ∀ F : Vec d L → Vec d L,
      normSq p i (fun σ => F (u σ a b)) =
        smEval p i (fun v => mean (fun x => F v x ^ 2))

def SmEnergyMeanStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System), SmFinite p d L i →
    ∀ (A : Finset (Torus d L)) (s : Torus d L),
      smEval p i (fun v => smEnergy A (smMode v) s) = smEnergy A (density p i) s

def SmMomentsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System), SpectrumFacts d L →
    SmFinite p d L i → ∀ (s : Torus d L) (a b : ℕ), a ≠ b →
      normSq p i (highField s a b) = smEnergy (highModes d L) (density p i) s ∧
      normSq p i (raw s a b) = smEnergy Finset.univ (density p i) s

def SmSpinMassStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L →
    ∀ t : SmPair d L, ∑ k, ‖ft (smOverlap t) k‖ ^ 2 = 1

def SmLowModeStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L →
    ∀ (v : Vec d L) (k s : Torus d L), k ∉ highModes d L → smOsc k s ≤ 4 →
      smOsc k s * smMode v k ≤ (4 * eta d ^ 2) * ‖ft v k‖ ^ 2

def SmComplementStatement : Prop :=
  ∀ (J : Type) [Fintype J] (A : Finset J) (f b : J → ℝ) (C : ℝ),
    0 ≤ C → (∀ k, 0 ≤ b k) → (∑ k, b k) = 1 →
    (∀ k, k ∉ A → f k ≤ C * b k) → (∑ k, f k) ≤ C + ∑ k ∈ A, f k

def SmAverageLeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System), SmFinite p d L i →
    ∀ (F G : Vec d L → ℝ) (C : ℝ), (∀ t, F (smOverlap t) ≤ C + G (smOverlap t)) →
      smEval p i F ≤ C + smEval p i G

def SmLowStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System), SpectrumFacts d L →
    SmFinite p d L i → ∀ s : Torus d L,
      smEnergy Finset.univ (density p i) s ≤
        4 * eta d ^ 2 + smEnergy (highModes d L) (density p i) s

end Parisi
