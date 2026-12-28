module
public import Parisi.PinSeries.Statements.Finite

namespace Parisi.PinSeries.Proofs

open Parisi MeasureTheory Set
open scoped Classical

private lemma boltzmann_singleton_real {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (H : X → ℝ) (x : X) :
    (boltzmann H).toMeasure.real {x} = Real.exp (H x) / ∑ y, Real.exp (H y) := by
  have hpos : 0 < ∑ y, Real.exp (H y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hnn : 0 ≤ Real.exp (H x) / ∑ y, Real.exp (H y) :=
    div_nonneg (Real.exp_pos _).le hpos.le
  have key : ∀ s : Finset X, (boltzmann H).toMeasure (↑s : Set X) =
      ∑ y ∈ s, ENNReal.ofReal (Real.exp (H y) / ∑ z, Real.exp (H z)) := by
    intro s
    unfold boltzmann
    exact PMF.toMeasure_apply_finset _ s
  have hm : (boltzmann H).toMeasure.real {x} =
      (ENNReal.ofReal (Real.exp (H x) / ∑ y, Real.exp (H y))).toReal := by
    rw [measureReal_def]
    have h1 := key {x}
    rw [Finset.coe_singleton, Finset.sum_singleton] at h1
    rw [h1]
  rw [hm, ENNReal.toReal_ofReal hnn]

private lemma psPin_split (d : Dim) (L : Side) {I J : Type} [Fintype I] [Fintype J]
    (A : PsRows d L I J) (w : J → ℝ) (B : Finset (Torus d L)) (z : I → ℝ) :
    psZ A (psPinned B w) z = ∑ σ : PsSpin d L,
      if σ ∈ pinEvent B then psZ (fun l => A (σ, l)) w z else 0 := by
  unfold psZ psPinned
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : σ ∈ pinEvent B <;> simp [h]

public theorem PsPinRatio : Parisi.PsPinRatioStatement := by
  intro _ hZ _ d L I J hI hJ A w B hw z
  have hpos : ∀ σ : PsSpin d L, 0 < psZ (fun l => A (σ, l)) w z :=
    fun σ => hZ I J (fun l => A (σ, l)) w hw z
  have e1 : ∀ σ : PsSpin d L, Real.exp (psH A w z σ) = psZ (fun l => A (σ, l)) w z := by
    intro σ
    unfold psH
    exact Real.exp_log (hpos σ)
  have hsum : ∑ σ : PsSpin d L, Real.exp (psH A w z σ) = psZ A (psWeights d L w) z := by
    simp only [e1, psZ, psWeights, Fintype.sum_prod_type]
  have hG : ∀ σ : PsSpin d L, (psG A w z).toMeasure.real {σ} =
      psZ (fun l => A (σ, l)) w z / psZ A (psWeights d L w) z := by
    intro σ
    unfold psG
    rw [boltzmann_singleton_real, e1, hsum]
  have hS : pinEvent B = ↑(Finset.univ.filter (fun σ : PsSpin d L => σ ∈ pinEvent B)) := by
    ext σ
    simp
  have hpin : (psG A w z).toMeasure.real (pinEvent B) =
      psZ A (psPinned B w) z / psZ A (psWeights d L w) z := by
    rw [hS, ← sum_measureReal_singleton]
    simp only [hG]
    rw [← Finset.sum_div, psPin_split, Finset.sum_filter]
  exact ⟨hpin, hG⟩

end Parisi.PinSeries.Proofs
