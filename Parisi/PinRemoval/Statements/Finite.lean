module
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Local Contracts

namespace PinRemoval
variable {U I : Type} {n : ℕ}

def Good (q : U → ℝ) : Prop := (∀ u, 0 ≤ q u) ∧ ∃ u, 0 < q u

def PM [Fintype U] (p : U → ℝ) : Prop := (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1

def normed [Fintype U] (r : U → ℝ) (u : U) : ℝ := r u / ∑ v, r v

def joint (p : U → ℝ) (t : Fin n → U) : ℝ := ∏ a, p (t a)

def testSum [Fintype U] (p : U → ℝ) (f : (Fin n → U) → ℝ) : ℝ :=
  ∑ t, joint p t * f t

variable [Fintype U] [Fintype I]

def rawMass (q : U → ℝ) (D : U → I → ℝ) (x : I → ℝ) (u : U) : ℝ :=
  q u * Real.exp (lin (D u) x)

def lawAt (q : U → ℝ) (D : U → I → ℝ) (x : I → ℝ) : U → ℝ :=
  normed (rawMass q D x)

def response (q : U → ℝ) (D : U → I → ℝ) (f : (Fin n → U) → ℝ) (x : I → ℝ) : ℝ :=
  testSum (lawAt q D x) f

def av (p g : U → ℝ) : ℝ := ∑ u, p u * g u

def slope (p g : U → ℝ) (t : Fin n → U) : ℝ :=
  (∑ a, g (t a)) - n * av p g

def diagCoef (p g : U → ℝ) (t : Fin n → U) : ℝ :=
  slope p g t ^ 2 - n * (av p (fun u => g u ^ 2) - av p g ^ 2)

def gram (r : I → ℝ) (D : U → I → ℝ) (u v : U) : ℝ := ∑ i, r i * (D u i * D v i)

def coef (p : U → ℝ) (C : U → U → ℝ) (t : Fin n → U) : ℝ :=
  (∑ a, ∑ b, C (t a) (t b)) - 2 * n * (∑ a, av p (C (t a))) -
    n * av p (fun u => C u u) + n * ((n : ℝ) + 1) * av p (fun u => av p (C u))

def contraction (p : U → ℝ) (C : U → U → ℝ) (f : (Fin n → U) → ℝ) : ℝ :=
  testSum p (fun t => f t * coef p C t)

def tr (r : I → ℝ) [DecidableEq I] (H : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, r i * secondDir H x (Pi.single i 1)

def derivData (p : (I → ℝ) → U → ℝ) (D : U → I → ℝ) (f : (Fin n → U) → ℝ)
    [DecidableEq I] (H : (I → ℝ) → ℝ) : Prop :=
  ∀ x i, fderiv ℝ H x (Pi.single i 1) =
      testSum (p x) (fun t => f t * slope (p x) (fun u => D u i) t) ∧
    secondDir H x (Pi.single i 1) =
      testSum (p x) (fun t => f t * diagCoef (p x) (fun u => D u i) t)

def rate (v w : I → ℝ) (q : U → ℝ) (D : U → I → ℝ) (f : (Fin n → U) → ℝ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, contraction (lawAt q D (heatPoint v w s z)) (gram (w-v) D) f
    ∂(iid I).toMeasure

end PinRemoval
open PinRemoval

def pinRemovalMassStatement : Prop :=
  ∀ (U I : Type) [Fintype U] [Fintype I] (q : U → ℝ) (D : U → I → ℝ), Good q →
    ∀ x, 0 < ∑ u, rawMass q D x u ∧ PM (lawAt q D x)

def pinRemovalJointStatement : Prop :=
  ∀ (U : Type) [Fintype U] (p : U → ℝ), PM p →
    ∀ n : ℕ, PM (fun t : Fin n → U => joint p t)

def pinRemovalAverageStatement : Prop :=
  ∀ (U : Type) [Fintype U] (p g : U → ℝ) (M : ℝ), PM p →
    (∀ u, |g u| ≤ M) → |av p g| ≤ M

def pinRemovalTestStatement : Prop :=
  ∀ (U : Type) [Fintype U] (p : U → ℝ) (n : ℕ) (f : (Fin n → U) → ℝ) (M : ℝ),
    PM p → (∀ t, |f t| ≤ M) → |testSum p f| ≤ M

def pinRemovalSmoothStatement : Prop :=
  ∀ (U I : Type) [Fintype U] [Fintype I] (q : U → ℝ) (D : U → I → ℝ),
    (∀ x, 0 < ∑ u, rawMass q D x u) →
    ∀ (n : ℕ) (f : (Fin n → U) → ℝ), ContDiff ℝ 2 (response q D f)

def pinRemovalAxisStatement : Prop :=
  ∀ (U I : Type) [Fintype U] [Fintype I] [DecidableEq I] (q : U → ℝ) (D : U → I → ℝ),
    (∀ x, 0 < ∑ u, rawMass q D x u) →
    ∀ (x : I → ℝ) (i : I) (u : U),
      HasDerivAt (fun s : ℝ => lawAt q D (x + s • Pi.single i 1) u)
        (lawAt q D x u * (D u i - av (lawAt q D x) (fun v => D v i))) 0

def pinRemovalProductStatement : Prop :=
  ∀ (U : Type) [Fintype U] (p : ℝ → U → ℝ) (g : U → ℝ),
    (∀ u, HasDerivAt (fun s => p s u) (p 0 u * (g u - av (p 0) g)) 0) →
    ∀ (n : ℕ) (t : Fin n → U),
      HasDerivAt (fun s => joint (p s) t) (joint (p 0) t * slope (p 0) g t) 0

def pinRemovalCenterStatement : Prop :=
  ∀ (U : Type) [Fintype U] (p : ℝ → U → ℝ) (g : U → ℝ),
    (∀ u, HasDerivAt (fun s => p s u) (p 0 u * (g u - av (p 0) g)) 0) →
    HasDerivAt (fun s => av (p s) g) (av (p 0) (fun u => g u ^ 2) - av (p 0) g ^ 2) 0

def pinRemovalBothStatement : Prop :=
  ∀ (U : Type) [Fintype U] (p : ℝ → U → ℝ) (g : U → ℝ) (n : ℕ) (f : (Fin n → U) → ℝ),
    (∀ t : Fin n → U,
      HasDerivAt (fun s => joint (p s) t) (joint (p 0) t * slope (p 0) g t) 0) →
    HasDerivAt (fun s => av (p s) g) (av (p 0) (fun u => g u ^ 2) - av (p 0) g ^ 2) 0 →
    HasDerivAt (fun s => testSum (p s) f)
      (testSum (p 0) (fun t => f t * slope (p 0) g t)) 0 ∧
    HasDerivAt (fun s => testSum (p s) (fun t => f t * slope (p s) g t))
      (testSum (p 0) (fun t => f t * diagCoef (p 0) g t)) 0

def pinRemovalDirectionsStatement : Prop :=
  ∀ (I : Type) [Fintype I] (H J K : (I → ℝ) → ℝ) (e : I → ℝ), ContDiff ℝ 2 H →
    (∀ x, HasDerivAt (fun s : ℝ => H (x + s • e)) (J x) 0 ∧
          HasDerivAt (fun s : ℝ => J (x + s • e)) (K x) 0) →
    ∀ x, fderiv ℝ H x e = J x ∧ secondDir H x e = K x

def pinRemovalDerivsStatement : Prop :=
  ∀ (U I : Type) [Fintype U] [Fintype I] [DecidableEq I] (q : U → ℝ) (D : U → I → ℝ),
    (∀ x, 0 < ∑ u, rawMass q D x u) →
    ∀ (n : ℕ) (f : (Fin n → U) → ℝ), ContDiff ℝ 2 (response q D f) →
      derivData (lawAt q D) D f (response q D f)

def pinRemovalDomStatement : Prop :=
  ∀ (U I : Type) [Fintype U] [Fintype I] [DecidableEq I] (p : (I → ℝ) → U → ℝ)
    (D : U → I → ℝ) (n : ℕ) (f : (Fin n → U) → ℝ),
    (∀ x, PM (p x)) →
    derivData p D f (fun x => testSum (p x) f) →
    heatDomination (fun x => testSum (p x) f)

def pinRemovalRankOneStatement : Prop :=
  ∀ (U : Type) [Fintype U] (p g : U → ℝ) (n : ℕ) (t : Fin n → U),
    diagCoef p g t = coef p (fun u v => g u * g v) t

def pinRemovalLinearityStatement : Prop :=
  ∀ (U I : Type) [Fintype U] [Fintype I] (p : U → ℝ) (C : I → U → U → ℝ)
    (r : I → ℝ) (n : ℕ) (t : Fin n → U),
    (∑ i, r i * coef p (C i) t) = coef p (fun u v => ∑ i, r i * C i u v) t

def pinRemovalCombineStatement : Prop :=
  ∀ (U I : Type) [Fintype U] [Fintype I] (p : U → ℝ) (D : U → I → ℝ)
    (r : I → ℝ) (n : ℕ) (t : Fin n → U),
    (∑ i, r i * diagCoef p (fun u => D u i) t) = coef p (gram r D) t

def pinRemovalSumStatement : Prop :=
  ∀ (U I : Type) [Fintype U] [Fintype I] (p : U → ℝ) (r : I → ℝ)
    (n : ℕ) (f : (Fin n → U) → ℝ) (c : I → (Fin n → U) → ℝ) (b : (Fin n → U) → ℝ),
    (∀ t, (∑ i, r i * c i t) = b t) →
    (∑ i, r i * testSum p (fun t => f t * c i t)) = testSum p (fun t => f t * b t)

def pinRemovalTraceStatement : Prop :=
  ∀ (U I : Type) [Fintype U] [Fintype I] [DecidableEq I] (p : (I → ℝ) → U → ℝ)
    (D : U → I → ℝ) (n : ℕ) (f : (Fin n → U) → ℝ) (H : (I → ℝ) → ℝ),
    derivData p D f H → ∀ r x, tr r H x = contraction (p x) (gram r D) f

def pinRemovalCoefStatement : Prop :=
  ∀ (U : Type) [Fintype U] (p : U → ℝ) (C : U → U → ℝ) (K : ℝ),
    (∀ g : U → ℝ, (∀ u, |g u| ≤ K) → |av p g| ≤ K) → 0 ≤ K → (∀ u v, |C u v| ≤ K) →
    ∀ (n : ℕ), 1 ≤ n → ∀ t : Fin n → U, |coef p C t| ≤ 6 * (n : ℝ)^2 * K

def pinRemovalBoundedStatement : Prop :=
  ∀ (U : Type) [Fintype U] (p : U → ℝ) (C : U → U → ℝ) (K : ℝ),
    PM p → 0 ≤ K → (∀ u v, |C u v| ≤ K) →
    ∀ (n : ℕ), 1 ≤ n → ∀ (f : (Fin n → U) → ℝ) (M : ℝ), 0 ≤ M → (∀ t, |f t| ≤ M) →
      |contraction p C f| ≤ 6 * (n : ℝ)^2 * K * M

def pinRemovalIntegralStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (v w : I → ℝ) (H T : (I → ℝ) → ℝ) (s : ℝ),
    (∀ i, Integrable (fun z => secondDir H (heatPoint v w s z) (Pi.single i 1))
      (iid I).toMeasure) →
    (∀ x, tr (w-v) H x = T x) →
    Integrable (fun z => T (heatPoint v w s z)) (iid I).toMeasure ∧
    heatRate v w H s = (1/2 : ℝ) * ∫ z, T (heatPoint v w s z) ∂(iid I).toMeasure

def pinRemovalHalfStatement : Prop :=
  ∀ (I : Type) (G : (I → ℝ) → ℝ) (R : ℝ),
    Integrable G (iid I).toMeasure → (∀ z, |G z| ≤ 6 * R) →
    |(1/2 : ℝ) * ∫ z, G z ∂(iid I).toMeasure| ≤ 3 * R

def pinRemovalPathStatement : Prop :=
  HeatStatement →
  ∀ (U I : Type) [Fintype U] [Fintype I] [DecidableEq I] (q : U → ℝ) (D : U → I → ℝ)
    (v w : I → ℝ) (K : ℝ) (n : ℕ) (f : (Fin n → U) → ℝ) (M : ℝ),
    Good q → (∀ i, 0 ≤ v i) → (∀ i, 0 ≤ w i) → 0 ≤ K →
    (∀ u u', |gram (w-v) D u u'| ≤ K) → 1 ≤ n → 0 ≤ M → (∀ t, |f t| ≤ M) →
    ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun z => response q D f (heatPoint v w s z)) (iid I).toMeasure ∧
      Integrable (fun z => contraction (lawAt q D (heatPoint v w s z)) (gram (w-v) D) f)
        (iid I).toMeasure ∧
      HasDerivWithinAt (heatMean v w (response q D f)) (rate v w q D f s) (Icc 0 1) s ∧
      |rate v w q D f s| ≤ 3 * ((n : ℝ)^2 * K * M)

def pinRemovalFiniteStatement : Prop :=
  HeatStatement →
  ∀ (U I : Type) [Fintype U] [Fintype I] [DecidableEq I] (q : U → ℝ) (D : U → I → ℝ)
    (v w : I → ℝ) (K : ℝ) (n : ℕ) (f : (Fin n → U) → ℝ) (M : ℝ),
    Good q → (∀ i, 0 ≤ v i) → (∀ i, 0 ≤ w i) → 0 ≤ K →
    (∀ u u', |gram (w-v) D u u'| ≤ K) → 1 ≤ n → 0 ≤ M → (∀ t, |f t| ≤ M) →
    |heatMean v w (response q D f) 1 - heatMean v w (response q D f) 0| ≤
      3 * ((n : ℝ)^2 * K * M)

end Parisi
