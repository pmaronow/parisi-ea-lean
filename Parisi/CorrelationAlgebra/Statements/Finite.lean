module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
namespace Parisi
open Parisi.Main

variable {V : Type}

def corrAlgLabels : Pattern → Fin 4 × Fin 4
  | .same => (0, 1)
  | .share => (0, 2)
  | .separate => (2, 3)

def corrAlgTest (c : Pattern) (x y : V) (s : Fin 4 → Spin V) : ℝ :=
  (sign (s 0 x) * sign (s 1 x)) *
    (sign (s (corrAlgLabels c).1 y) * sign (s (corrAlgLabels c).2 y))

def corrAlgSite [Fintype V] [DecidableEq V] (w : Spin V → ℝ) (x : V) : ℝ :=
  ∑ s, w s * sign (s x)

def corrAlgPair [Fintype V] [DecidableEq V] (w : Spin V → ℝ) (x y : V) : ℝ :=
  ∑ s, w s * (sign (s x) * sign (s y))

def corrAlgFiniteMixed [Fintype V] [DecidableEq V] (w : Spin V → ℝ)
    (c : Pattern) (x y : V) : ℝ :=
  ∑ s : Fin 4 → Spin V, (∏ i, w (s i)) * corrAlgTest c x y s

def corrAlgValue (c : Pattern) (T a b : ℝ) : ℝ :=
  match c with
  | .same => T ^ 2
  | .share => T * a * b
  | .separate => a ^ 2 * b ^ 2

def corrAlgAvg (B : Finset V) (F : V → V → ℝ) : ℝ :=
  (∑ x ∈ B, ∑ y ∈ B, F x y) / (B.card : ℝ) ^ 2

def corrAlgSameWindowStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Spin V → ℝ), (∑ s, w s) = 1 →
    ∀ B : Finset V, corrAlgAvg B (corrAlgFiniteMixed w .same) =
      corrAlgAvg B (fun x y => corrAlgPair w x y ^ 2)

def corrAlgShareWindowStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Spin V → ℝ), (∑ s, w s) = 1 →
    ∀ B : Finset V, corrAlgAvg B (corrAlgFiniteMixed w .share) =
      corrAlgAvg B (fun x y => corrAlgPair w x y * corrAlgSite w x * corrAlgSite w y)

def corrAlgSeparateWindowStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Spin V → ℝ) (B : Finset V),
    corrAlgAvg B (corrAlgFiniteMixed w .separate) =
      corrAlgAvg B (fun x y => corrAlgSite w x ^ 2 * corrAlgSite w y ^ 2)

def corrAlgConnectedWindowStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Spin V → ℝ), (∑ s, w s) = 1 →
    ∀ B : Finset V,
      corrAlgAvg B (fun x y => (corrAlgPair w x y - corrAlgSite w x * corrAlgSite w y) ^ 2) =
        corrAlgAvg B (corrAlgFiniteMixed w .same) -
        2 * corrAlgAvg B (corrAlgFiniteMixed w .share) +
        corrAlgAvg B (corrAlgFiniteMixed w .separate)

def corrAlgSwapStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Spin V → ℝ) (c : Pattern) (x y : V),
    corrAlgFiniteMixed w c x y = corrAlgFiniteMixed w c y x

def corrAlgPolarizeStatement : Prop :=
  ∀ (V : Type) (F H : V → V → ℝ),
    (∀ i j, F i j = F j i) → (∀ i j, H i j = H j i) →
    (∀ B : Finset V, corrAlgAvg B F = corrAlgAvg B H) →
    ∀ x y, F x y = H x y

def corrAlgFiniteMomentsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Spin V → ℝ), (∑ s, w s) = 1 →
    ∀ (c : Pattern) (x y : V), corrAlgFiniteMixed w c x y =
      corrAlgValue c (corrAlgPair w x y) (corrAlgSite w x) (corrAlgSite w y)

def corrAlgFiniteConnectedStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Spin V → ℝ), (∑ s, w s) = 1 →
    ∀ x y, (corrAlgPair w x y - corrAlgSite w x * corrAlgSite w y) ^ 2 =
      corrAlgFiniteMixed w .same x y - 2 * corrAlgFiniteMixed w .share x y +
        corrAlgFiniteMixed w .separate x y

end Parisi
