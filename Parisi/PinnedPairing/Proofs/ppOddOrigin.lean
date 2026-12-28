module
public import Parisi.PinnedPairing.Statements.Expectations

namespace Parisi.PinnedPairing.Proofs

open Parisi Parisi.Spatial MeasureTheory

variable {d : Dim} {L : Side}

private theorem ppOO_expect_eq_integral (p : Parameters) (i : System) (F : Test d L) :
    expect p i ∅ F = ∫ ω, ppInner F (ppLaw p i ∅ ω) ∂(ambient d L) := rfl

private theorem ppOO_inner_add (U V : Test d L) (G : Law (Spin (Torus d L)))
    (hU : Integrable U (replicas G).toMeasure) (hV : Integrable V (replicas G).toMeasure) :
    ppInner (fun σ => U σ + V σ) G = ppInner U G + ppInner V G := by
  unfold ppInner
  exact integral_add hU hV

private theorem ppOO_inner_const_mul (c : ℝ) (F : Test d L) (G : Law (Spin (Torus d L))) :
    ppInner (fun σ => c * F σ) G = c * ppInner F G := by
  unfold ppInner
  exact integral_const_mul c _

private theorem ppOO_expect_add (p : Parameters) (i : System) (hg : ppGood p i d L)
    {n : ℕ} {U V : Test d L} (hU : First n U) (hV : First n V) :
    expect p i ∅ (fun σ => U σ + V σ) = expect p i ∅ U + expect p i ∅ V := by
  have hU' := hg ∅ n U hU
  have hV' := hg ∅ n V hV
  simp only [ppOO_expect_eq_integral]
  rw [← integral_add hU'.2 hV'.2]
  congr 1
  funext ω
  exact ppOO_inner_add U V (ppLaw p i ∅ ω) (hU'.1 _) (hV'.1 _)

private theorem ppOO_expect_const_mul (p : Parameters) (i : System) (c : ℝ) (F : Test d L) :
    expect p i ∅ (fun σ => c * F σ) = c * expect p i ∅ F := by
  simp only [ppOO_expect_eq_integral]
  rw [← integral_const_mul c]
  congr 1
  funext ω
  exact ppOO_inner_const_mul c F (ppLaw p i ∅ ω)

private theorem ppOO_expect_flip (p : Parameters) (i : System) (r : Torus d L) (n : ℕ)
    (F : Test d L) (haux : auxFacts p d L) (hgeo : ppGeometry d L) (hF : First n F) :
    expect p i ∅ (fun σ => F (flipped σ r)) = expect p i ∅ F := by
  unfold auxFacts at haux
  obtain ⟨-, -, -, -, -, -, -, hperm⟩ := haux
  unfold ppGeometry at hgeo
  have h := hperm i ∅ n F hF (Equiv.subLeft r) (fun x y => hgeo.2.2.2.2 r x y)
  rw [Finset.image_empty] at h
  exact h

private theorem ppOO_first_mul {n : ℕ} {U V : Test d L} (hU : First n U) (hV : First n V) :
    First n (fun σ => U σ * V σ) := by
  intro σ τ h
  show U σ * V σ = U τ * V τ
  rw [hU σ τ h, hV σ τ h]

private theorem ppOO_first_flip (r : Torus d L) {n : ℕ} {F : Test d L} (hF : First n F) :
    First n (fun σ => F (flipped σ r)) := by
  intro σ τ h
  apply hF
  intro j hj
  funext z
  exact congrFun (h j hj) (r - z)

public theorem ppOddOrigin : Parisi.ppOddOriginStatement := by
  unfold Parisi.ppOddOriginStatement
  intro d L p i n r U V haux hgeo hgood hU hV hodd
  have hW : First n (fun σ => U σ * V σ) := ppOO_first_mul hU hV
  have hWf : First n (fun σ => U (flipped σ r) * V (flipped σ r)) :=
    ppOO_first_mul (ppOO_first_flip r hU) (ppOO_first_flip r hV)
  have hrefl : expect p i ∅ (fun σ => U (flipped σ r) * V (flipped σ r)) =
      expect p i ∅ (fun σ => U σ * V σ) :=
    ppOO_expect_flip p i r n (fun σ => U σ * V σ) haux hgeo hW
  have hpt : (fun σ => (U σ - U (flipped σ r)) / 2 * V σ) =
      fun σ => (1/2 : ℝ) * (U σ * V σ + U (flipped σ r) * V (flipped σ r)) := by
    funext σ
    rw [hodd σ]
    ring
  have hsum : expect p i ∅
      (fun σ => (1/2 : ℝ) * (U σ * V σ + U (flipped σ r) * V (flipped σ r))) =
      (1/2 : ℝ) * (expect p i ∅ (fun σ => U σ * V σ) +
        expect p i ∅ (fun σ => U (flipped σ r) * V (flipped σ r))) := by
    rw [ppOO_expect_const_mul, ppOO_expect_add p i hgood hW hWf]
  rw [hpt, hsum, hrefl]
  ring

end Parisi.PinnedPairing.Proofs
