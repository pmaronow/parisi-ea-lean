module
public import Parisi.ComparisonRecursion.Statements.Telescope

namespace Parisi.ComparisonRecursion.Proofs

open MeasureTheory Parisi.Spatial

private def pinnedTest {d : Dim} {L : Side} (B : Finset (Torus d L)) (F : Test d L) :
    Test d L :=
  fun σ => F (fun j x => if x ∈ B then true else σ j x)

private theorem pin_replace_eq {d : Dim} {L : Side} (B : Finset (Torus d L)) (F : Test d L)
    (σ : ℕ → Spin (Torus d L)) (hσ : ∀ j, σ j ∈ pinEvent B) :
    pinnedTest B F σ = F σ := by
  unfold pinnedTest
  congr 1
  funext j x
  by_cases hx : x ∈ B
  · have h : ∀ y ∈ B, σ j y = true := hσ j
    simp [hx, h x hx]
  · simp [hx]

private theorem markedAverage_pin (hpin : Parisi.CRPinSupportStatement) (p : Parameters)
    {d : Dim} {L : Side} (K : Mat d L) (a : Vec d L) (B : Finset (Torus d L)) (F : Test d L)
    (hpos : ∀ ω, 0 < ((auxSpin p K a).realized ω).toMeasure.real (pinEvent B)) :
    markedAverage p K a B (fun _ => F) = markedAverage p K a B (fun _ => pinnedTest B F) := by
  unfold Parisi.CRPinSupportStatement at hpin
  unfold markedAverage
  congr 1
  funext ω
  apply integral_congr_ae
  have h : ∀ᵐ σ ∂(replicas ((auxSpin p K a).conditionPlus B ω)).toMeasure,
      ∀ j, σ j ∈ pinEvent B :=
    hpin d L B ((auxSpin p K a).realized ω) (hpos ω)
  filter_upwards [h] with σ hσ
  exact (pin_replace_eq B F σ hσ).symm

private theorem expect_pin (hpin : Parisi.CRPinSupportStatement) (p : Parameters)
    {d : Dim} {L : Side} (B : Finset (Torus d L)) (F : Test d L) (i : Parisi.Spatial.System)
    (hA : auxFacts p d L) :
    expect p i B F = expect p i B (pinnedTest B F) := by
  obtain ⟨_, _, _, _, _, hK, _, _⟩ := hA
  unfold expect
  exact markedAverage_pin hpin p (torusK d L) (amp d L i ∅) B F
    (fun ω => (hK (torusK d L) (amp d L i ∅) B).2 ω)

public theorem CRFreeze : Parisi.CRFreezeStatement := by
  intro hpin p d L B hA n v R F hF
  unfold AdmissibleTest at hF
  obtain ⟨hU, Z, hcard, hrad, hat⟩ := hF
  unfold UnitTest at hU
  unfold AtSites at hat
  have hsub : Z \ B ⊆ Z := fun x hx => (Finset.mem_sdiff.mp hx).1
  refine ⟨Z \ B, pinnedTest B F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact hU _
  · intro σ τ hστ
    unfold pinnedTest
    apply hat
    intro i hi x hx
    by_cases hxB : x ∈ B
    · simp [hxB]
    · have hxZ : x ∈ Z \ B := Finset.mem_sdiff.mpr ⟨hx, hxB⟩
      simp [hxB]
      exact hστ i hi x hxZ
  · exact (Finset.card_le_card hsub).trans hcard
  · intro x hx
    exact hrad x (Finset.mem_sdiff.mp hx).1
  · exact Finset.disjoint_left.mpr fun x hx hxB => (Finset.mem_sdiff.mp hx).2 hxB
  · unfold crDiff
    rw [expect_pin hpin p B F Parisi.Spatial.System.original hA,
      expect_pin hpin p B F Parisi.Spatial.System.auxiliary hA]

end Parisi.ComparisonRecursion.Proofs
