module
public import Parisi.Local.Retention
public import Parisi.Cascade.Defs

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal ContDiff

namespace Parisi.Contracts
open Parisi.Local

def GaussianStatement : Prop :=
  (∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
    (∃ C : ℝ, 0 < C ∧ ∀ x, |f x| + |deriv f x| ≤ Real.exp (C * (1 + |x|))) →
    Integrable (fun x => x * f x) standard ∧ Integrable (deriv f) standard ∧
    (∫ x, x * f x ∂standard) = ∫ x, deriv f x ∂standard) ∧
  (∀ (I : Type) [Fintype I] (C : ℝ), Integrable (envelope (I := I) C) (iid I).toMeasure) ∧
  (∀ (I : Type) [Fintype I] (a : I → ℂ),
    Integrable (fun z : I → ℝ => Complex.exp (∑ i, a i * ↑(z i))) (iid I).toMeasure ∧
    (∫ z : I → ℝ, Complex.exp (∑ i, a i * ↑(z i)) ∂(iid I).toMeasure) =
      Complex.exp ((∑ i, a i ^ 2) / 2)) ∧
  (∀ (I : Type) [Fintype I] (a b : I → ℝ),
    (iid I).toMeasure.map (lin a) = gaussianReal 0 (sqNorm a).toNNReal ∧
    (∫ z, lin a z * lin b z ∂(iid I).toMeasure) = lin a b) ∧
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
      (A : K → I → ℝ) (B : K → J → ℝ), (∀ i j, lin (A i) (A j) = lin (B i) (B j)) →
    (iid I).map (fun z i => lin (A i) z) = (iid J).map (fun z i => lin (B i) z)

def HeatStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (v w : I → ℝ) (f : (I → ℝ) → ℝ),
    (∀ i, 0 ≤ v i) → (∀ i, 0 ≤ w i) → ContDiff ℝ 2 f → heatDomination f →
    ContinuousOn (heatRate v w f) (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun z => f (heatPoint v w s z)) (iid I).toMeasure ∧
      (∀ i, Integrable (fun z => secondDir f (heatPoint v w s z) (Pi.single i 1))
        (iid I).toMeasure) ∧
      HasDerivWithinAt (heatMean v w f) (heatRate v w f s) (Icc 0 1) s

def ConcentrationStatement : Prop :=
  ∀ (I : Type) [Fintype I] (P : Law (I → ℝ)), strongLaw 1 P →
    ∀ (f : (I → ℝ) → ℝ) (L : ℝ), 0 < L → lip L f →
      Integrable f P.toMeasure ∧ ∀ t : ℝ, 0 < t →
        P.toMeasure.real {x | t ≤ |f x - ∫ y, f y ∂P.toMeasure|} ≤
          2 * Real.exp (-(t^2) / (2 * L^2))

def ChainingStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (J T : Type) [Fintype J] [Fintype T] [Nonempty T]
    (P : Law (T → ℝ)) (h : T → J → ℝ),
    (∀ v, Integrable (fun x => x v) P.toMeasure ∧ (∫ x, x v ∂P.toMeasure) = 0) →
    (∀ v w, h v = h w → ∀ᵐ x ∂P.toMeasure, x v = x w) →
    (∀ v w, h v ≠ h w → ∀ t : ℝ, 0 < t →
      P.toMeasure.real {x | t ≤ |x v - x w|} ≤
        2 * Real.exp (-(t^2) / (2 * sqNorm (h v - h w)))) →
    (∫ x, maxVal x ∂P.toMeasure) ≤ C * ∫ g, maxVal (fun v => lin (h v) g) ∂(iid J).toMeasure

def BrascampStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Law (I → ℝ)) (c : ℝ),
    0 < c → strongLaw c P →
    (∀ f : (I → ℝ) → ℝ, ContDiff ℝ ∞ f → Integrable (fun x => f x ^ 2) P.toMeasure →
      Integrable (energyGrad f) P.toMeasure →
      c * varOf P f ≤ ∫ x, energyGrad f x ∂P.toMeasure) ∧
    ∀ (L : ℝ) (f : (I → ℝ) → ℝ), 0 ≤ L → lip L f →
      Integrable (fun x => f x ^ 2) P.toMeasure ∧ c * varOf P f ≤ L ^ 2

def MaximaStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (I J T : Type) [Fintype I] [Fintype J] [Fintype T] [Nonempty T]
      (P : Law (I → ℝ)) (F : T → (I → ℝ) → ℝ) (h : T → J → ℝ),
    strongLaw 1 P → (∀ v, ∃ L, 0 ≤ L ∧ lip L (F v)) →
    (∀ v w x y, ((F v x - F w x) - (F v y - F w y)) ^ 2 ≤
      sqNorm (h v - h w) * sqNorm (x - y)) →
    Integrable (fun x => maxVal (fun v => F v x - ∫ z, F v z ∂P.toMeasure)) P.toMeasure ∧
    (∫ x, maxVal (fun v => F v x - ∫ z, F v z ∂P.toMeasure) ∂P.toMeasure) ≤
      C *  ∫ g, maxVal (fun v => lin (h v) g) ∂(iid J).toMeasure

def GaugeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    (∀ σ, (iid (Features V)).map (gaugeNoise σ) = iid (Features V)) ∧
    (∀ σ τ z, spinWeight a (gaugeNoise σ z) τ = spinWeight a z (spinProduct σ τ)) ∧
    (∃ P : Law (Noise V), P.toMeasure = marginalGauge a ∧ strongLaw 1 P) ∧
    (∀ f : Noise V → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
      (∫ z, ∑ σ, spinWeight a z σ * f (gaugeNoise σ z) ∂(iid (Features V)).toMeasure) =
        ∫ z, f z ∂marginalGauge a) ∧
    ∀ τ : Spin V,
      (∀ f : Noise V → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
        (∫ z, ∑ σ, spinWeight a z σ * spinWeight a z (spinProduct σ τ) *
          f (gaugeNoise σ z) ∂(iid (Features V)).toMeasure) = ∫ z, f z ∂jointGauge a τ) ∧
      ∃ (P : Law (Noise V)) (w : ℝ), 0 < w ∧ jointGauge a τ = ENNReal.ofReal w • P.toMeasure ∧
        strongLaw 1 P ∧ ∀ e : Edge V, edgeSign τ e = -1 →
          Integrable (fun z => z (Sum.inr e)) P.toMeasure ∧
          (∫ z, z (Sum.inr e) ∂P.toMeasure) = 0

def ConcavityStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ), (∀ j, 0 ≤ h j) →
    ConcaveOn ℝ {s : Edge V → ℝ | ∀ i, 0 ≤ s i} (free h) ∧
    (∀ e, ContinuousOn (fun s => edgeMoment h s e) {s | ∀ i, 0 ≤ s i}) ∧
    ∀ (s w : Edge V → ℝ), (∀ e, 0 ≤ s e) → (∀ e, 0 ≤ w e) →
      free h w - free h s ≤ varianceRate h s w 0 ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => free h (fun j => (1-r)*s j + r*w j))
          (varianceRate h s w u) (Icc 0 1) u

def ProfileStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (C : Radius), ValidProfile K → (∀ i, row K i ≤ C.val) →
    (∀ i,
      GramLaw (fullLaw p C K i) ∧ GramLaw (minusLaw p C K i) ∧
      (∀ᵐ R ∂(fullLaw p C K i).toMeasure, ∀ a, (R a a).val = row K i) ∧
      (∀ᵐ R ∂(minusLaw p C K i).toMeasure, ∀ a, (R a a).val = row K i) ∧
      (∀ f : C(Overlaps C.val, ℝ),
        (∫ R, f R ∂(fullLaw p C K i).toMeasure) =
          average (profileEnsemble p K) (fun σ => f (fun j k => clip C (weighted (K i) σ j k))) ∧
        (∫ R, f R ∂(minusLaw p C K i).toMeasure) =
          average (profileEnsemble p (cavityProfile K i))
            (fun σ => f (fun j k => clip C (weighted (fun x : Outside i => K i x.val) σ j k)))) ∧
      (∀ h, siteI p K i h = Cascade.cavityI p (minusLaw p C K i) h) ∧
      (∀ h, Real.log (2 * Real.cosh h) ≤ siteI p K i h ∧
        siteI p K i h ≤ Real.log (2 * Real.cosh h) + p.t * row K i / 2) ∧
      Integrable (siteI p K i) (gaussianReal 0 p.γ.toNNReal) ∧
      Fintype.card V * pressure p K -
        Fintype.card (Outside i) * pressure p (cavityProfile K i) = atField p (siteI p K i)) ∧
    first p K = mean (fun i => ∑ j, K i j * pairQ p K i j) ∧
    second p K = mean (fun i => ∑ j, ∑ k, K i j * K i k * pairQ p K j k) ∧
    second p K = mean (fun i => secondTest C (fullLaw p C K i))

def PermutationsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
      (K : Profile V) (C : Radius), 2 ≤ Fintype.card V → ValidProfile K →
    (∀ i, row K i ≤ C.val) →
    pressure p K ≤ optimum p + p.t / 4 *
      max (mean (row K) - (1 - 1 / (Fintype.card V : ℝ))) 0 ∧
    (∀ x y, x ≠ y → 0 ≤ transposition p K x y) ∧
    second p K ≤ first p K + C.val * Real.sqrt (defect K) + thin K

def FactorStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (n : ℕ) (L M : ℝ),
    2 ≤ n → 0 ≤ L → 0 ≤ M → ∃ B : ℝ, 0 < B ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V)
      (F : Test n) (φ : ℝ → ℝ → ℂ), ValidProfile K → (∀ i, row K i ≤ C.val) →
      lip L F → (∀ a b c d, ‖φ a b - φ c d‖ ^ 2 ≤ M^2 * ((a-c)^2 + (b-d)^2)) →
      (∀ i, factorIntegrable p K i F φ) ∧
      mean (fun i => ‖factorCov p K i F φ‖) ≤ B * Real.sqrt (thin K)

def BranchStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ (n : ℕ) (F : Test n) (freq L : ℝ), 2 ≤ n → 0 ≤ L → lip L F →
    ∀ linear : Bool, (∀ k i, branchIntegrable p (D k).K i F freq linear) ∧
    Tendsto
      (fun k => mean (fun i => ‖coefficient p (D k).K i F freq linear‖)) atTop (𝓝 0)

def ShiftedFieldsStatement : Prop :=
  ∀ (I : Type) [Fintype I] (γ : ℝ) (v : I → ℝ), 0 < γ → (∀ j, 0 ≤ v j) →
    (iid (I ⊕ I)).map (shiftedPair γ v) = (iid (I ⊕ I)).map (regressedPair γ v) ∧
    ∀ (f : (I → ℝ) → ℝ) (M : ℝ), Measurable f → 0 ≤ M → (∀ x, |f x| ≤ M) →
      |scaledMean (fun i => γ + v i) f - scaledMean (fun _ => γ) f| ≤
        M / γ * Real.sqrt (sqNorm v)

def RegressionStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ (n : ℕ) (F : Test n) (freq L : ℝ), 2 ≤ n → 0 ≤ L → lip L F →
    Tendsto (fun k => mean (fun i =>
      |lawMean (fullLaw p C (D k).K i) F - lawMean (minusLaw p C (D k).K i) F|))
      atTop (𝓝 0) ∧
    Tendsto (fun k => mean (fun i => ‖ggError p (minusLaw p C (D k).K i) F freq‖))
      atTop (𝓝 0)

def TypicalStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    (∃ (k : ℕ → ℕ) (Y : Law OrderLaw), StrictMono k ∧ convergesToMixture p C (D ∘ k) Y) ∧
    ∀ Θ : Law (Law (Overlaps C.val) × Law (Overlaps C.val)),
      (∀ f : C(Law (Overlaps C.val) × Law (Overlaps C.val), ℝ),
        Tendsto (fun n => mean (fun i =>
          f (fullLaw p C (D n).K i, minusLaw p C (D n).K i)))
          atTop (𝓝 (∫ x, f x ∂Θ.toMeasure))) →
      ∃ Y : Law OrderLaw, ∀ f : C(Law (Overlaps C.val) × Law (Overlaps C.val), ℝ),
        (∫ x, f x ∂Θ.toMeasure) = ∫ ν, f (enclosed C ν, enclosed C ν) ∂Y.toMeasure

def LowerStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, optimum p - ε ≤ increment p (D n).K) ∧
    ∀ Y : Law OrderLaw, convergesToMixture p C D Y →
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop,
        ∀ h ∈ Icc (-R) R, |barI p (D n).K h - mixI p Y h| ≤ ε) ∧
      Integrable (mixI p Y) (gaussianReal 0 p.γ.toNNReal) ∧
      Tendsto (fun n => atField p (barI p (D n).K)) atTop (𝓝 (atField p (mixI p Y))) ∧
      Tendsto (fun n => second p (D n).K) atTop
        (𝓝 (∫ ν, moment ν 2 ∂Y.toMeasure)) ∧
      Tendsto (fun n => increment p (D n).K -
        p.t / 4 * (first p (D n).K - second p (D n).K)) atTop
        (𝓝 (∫ ν, functional p ν ∂Y.toMeasure))

def RetentionIdentityStatement : Prop :=
  ∀ p : Parameters, ∃ B : ℝ, 0 < B ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V), ValidProfile K →
      |increment p K| ≤ B * (1 + mean (row K)) ∧
      (∀ α ∈ Ioo (0 : ℝ) 1,
        distinguished α (fun _ : Finset V => 1) = 1 ∧
        distinguished α (fun s => mean (row (retained K α s))) = mean (row K) ∧
        distinguished α (fun s => thin (retained K α s)) = thin K / α ∧
        distinguished α (fun s => defect (retained K α s)) =
          defect K + (1 - α) / α * thin K ∧
        HasDerivAt (scaledPressure p K) (meanIncrement p K α) α) ∧
      IntegrableOn (meanIncrement p K) (Ioo (0 : ℝ) 1) ∧
      pressure p K = ∫ α in Ioo (0 : ℝ) 1, meanIncrement p K α

def RetentionStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    (∀ n, IntegrableOn (meanGap p (D n).K) (Ioo (0 : ℝ) 1)) ∧
    Tendsto (fun n => ∫ α in Ioo (0 : ℝ) 1, meanGap p (D n).K α) atTop (𝓝 0)

def SensitivityStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (C : Radius) (K K' : Profile V), ValidProfile K → ValidProfile K' →
    (∀ i, row K i ≤ C.val) → (∀ i, row K' i ≤ C.val) →
    |correction p K' - correction p K| ≤
      Real.sqrt (p.t * C.val * amplitudeCost p K K' / (2 * Fintype.card V)) ∧
    |1 - oddField p K id / p.γ -
      mean (fun i => average (profileEnsemble p K) (fun σ => weighted (K i) σ 0 1))| ≤
        Real.sqrt (defect K) ∧
    ∀ ψ : ℝ → ℝ, (∀ x, ψ (-x) = -ψ x) → (∀ x y, |ψ x - ψ y| ≤ 2 * |x-y|) →
      oddField p K ψ = atField p (fun h => ψ h * deriv (barI p K) h) ∧
      |oddField p K' ψ - oddField p K ψ| ≤
        2 * Real.sqrt (p.γ * amplitudeCost p K K' / Fintype.card V)

def StabilityStatement : Prop :=
  ∀ (p : Parameters) (C C' : Radius) (D : ℕ → System)
      (K' : ∀ n, Profile (D n).V) (h : ∀ n, ValidProfile (K' n)),
    regular C D → regular C' (changed D K' h) → closeCost p D K' →
    Tendsto (fun n => increment p (K' n) - increment p (D n).K) atTop (𝓝 0)

def NearFullStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∃ (α : ℕ → ℝ) (s : ∀ n, Finset (D n).V),
      (∀ n, α n ∈ Ioo (1/2 : ℝ) 1 ∧ (s n).Nonempty) ∧
      Tendsto α atTop (𝓝 1) ∧
      Tendsto (fun n => ((s n).card : ℝ) / Fintype.card (D n).V) atTop (𝓝 1) ∧
      Tendsto (fun n => increment p (retained (D n).K (α n) (s n))) atTop (𝓝 (optimum p)) ∧
      Tendsto (fun n => thin (retained (D n).K (α n) (s n))) atTop (𝓝 0) ∧
      Tendsto (fun n => defect (retained (D n).K (α n) (s n))) atTop (𝓝 0) ∧
      let K' := fun n => restored (D n).K (α n) (s n)
      ∃ (h : ∀ n, ValidProfile (K' n)) (C' : Radius),
        C'.val = 2 * C.val ∧ regular C' (changed D K' h) ∧ closeCost p D K' ∧
        Tendsto (fun n => increment p (K' n)) atTop (𝓝 (optimum p))

def ProfileLimitStatement : Prop :=
  Targets.torus_neighborhoodStatement ∧
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    Tendsto (fun n => increment p (D n).K) atTop (𝓝 (optimum p)) ∧
    ∀ (n : ℕ) (_hn : 0 < n) (F : C(Block C.val n, ℝ)),
      Tendsto (fun k => mean (fun i =>
        |lawTest F (fullLaw p C (D k).K i) - lawTest F (enclosed C (parisiMeasure p))| +
        |lawTest F (minusLaw p C (D k).K i) - lawTest F (enclosed C (parisiMeasure p))|))
        atTop (𝓝 0)

end Parisi.Contracts
