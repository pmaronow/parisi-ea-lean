module
public import Parisi.GrowingComparison.Statements.Expectation

namespace Parisi.GrowingComparison.Proofs
open MeasureTheory

variable {d : Dim} {L : Side}

theorem expect_eq (p : Parameters) (i : Spatial.System) (B : Finset (Torus d L))
    (F : Spatial.Test d L) :
    Spatial.expect p i B F =
      ∫ ω, ∫ σ, F σ ∂(replicas (gcLaw p i B ω)).toMeasure ∂(Spatial.ambient d L) :=
  rfl

theorem expect_mono_of (p : Parameters) (i : Spatial.System) (B : Finset (Torus d L))
    (F G : Spatial.Test d L)
    (hF : ∀ ω, Integrable F (replicas (gcLaw p i B ω)).toMeasure)
    (hG : ∀ ω, Integrable G (replicas (gcLaw p i B ω)).toMeasure)
    (hFo : Integrable (fun ω => ∫ σ, F σ ∂(replicas (gcLaw p i B ω)).toMeasure)
      (Spatial.ambient d L))
    (hGo : Integrable (fun ω => ∫ σ, G σ ∂(replicas (gcLaw p i B ω)).toMeasure)
      (Spatial.ambient d L))
    (hFG : ∀ σ, F σ ≤ G σ) :
    Spatial.expect p i B F ≤ Spatial.expect p i B G := by
  rw [expect_eq, expect_eq]
  exact integral_mono hFo hGo fun ω => integral_mono (hF ω) (hG ω) (fun σ => hFG σ)

theorem expect_add_of (p : Parameters) (i : Spatial.System) (B : Finset (Torus d L))
    (F G : Spatial.Test d L)
    (hF : ∀ ω, Integrable F (replicas (gcLaw p i B ω)).toMeasure)
    (hG : ∀ ω, Integrable G (replicas (gcLaw p i B ω)).toMeasure)
    (hFo : Integrable (fun ω => ∫ σ, F σ ∂(replicas (gcLaw p i B ω)).toMeasure)
      (Spatial.ambient d L))
    (hGo : Integrable (fun ω => ∫ σ, G σ ∂(replicas (gcLaw p i B ω)).toMeasure)
      (Spatial.ambient d L)) :
    Spatial.expect p i B (fun σ => F σ + G σ) =
      Spatial.expect p i B F + Spatial.expect p i B G := by
  rw [expect_eq, expect_eq, expect_eq, ← integral_add hFo hGo]
  congr 1
  funext ω
  exact integral_add (hF ω) (hG ω)

theorem expect_smul_of (p : Parameters) (i : Spatial.System) (B : Finset (Torus d L))
    (t : ℝ) (F : Spatial.Test d L) :
    Spatial.expect p i B (fun σ => t * F σ) = t * Spatial.expect p i B F := by
  rw [expect_eq, expect_eq]
  simp only [integral_const_mul]

theorem expect_const_of (p : Parameters) (i : Spatial.System) (B : Finset (Torus d L))
    (t : ℝ) [IsProbabilityMeasure (Spatial.ambient d L)] :
    Spatial.expect p i B (fun _ => t) = t := by
  rw [expect_eq]
  simp [integral_const]

public theorem gcLaws : Parisi.gcLawsStatement := by
  unfold Parisi.gcLawsStatement
  intro p d L hreg
  unfold Parisi.gcRegular at hreg
  obtain ⟨hprob, hcomp⟩ := hreg
  have : IsProbabilityMeasure (Parisi.Spatial.ambient d L) := hprob
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i B F G hF hG hFG
    obtain ⟨hF1, hF2⟩ := hcomp i B F hF
    obtain ⟨hG1, hG2⟩ := hcomp i B G hG
    exact expect_mono_of p i B F G hF1 hG1 hF2 hG2 hFG
  · intro i B F G hF hG
    obtain ⟨hF1, hF2⟩ := hcomp i B F hF
    obtain ⟨hG1, hG2⟩ := hcomp i B G hG
    exact expect_add_of p i B F G hF1 hG1 hF2 hG2
  · intro i B t F _hF
    exact expect_smul_of p i B t F
  · intro i B t
    exact expect_const_of p i B t

end Parisi.GrowingComparison.Proofs
