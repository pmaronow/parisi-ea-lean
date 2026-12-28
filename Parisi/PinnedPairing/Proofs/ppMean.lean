module
public import Parisi.PinnedPairing.Statements.Expectations

namespace Parisi.PinnedPairing.Proofs
open Parisi Parisi.Spatial MeasureTheory

private theorem ppInner_mean {d : Dim} {L : Side} (Z : Spatial.Field d L)
    (G : Law (Spin (Torus d L)))
    (hU : ∀ x : Torus d L, Integrable (fun σ => Z σ x) (replicas G).toMeasure) :
    ppInner (fun σ => Parisi.mean (Z σ)) G =
      (∑ x, ppInner (fun σ => Z σ x) G) / (Fintype.card (Torus d L) : ℝ) := by
  have h1 : ∫ σ, (∑ x, Z σ x) ∂(replicas G).toMeasure =
      ∑ x, ∫ σ, Z σ x ∂(replicas G).toMeasure :=
    MeasureTheory.integral_finsetSum Finset.univ (fun x _ => hU x)
  have h2 : ∀ σ, Parisi.mean (Z σ) = (∑ x, Z σ x) / (Fintype.card (Torus d L) : ℝ) :=
    fun σ => rfl
  simp only [ppInner, h2]
  rw [MeasureTheory.integral_div, h1]

public theorem ppMean : Parisi.ppMeanStatement := by
  intro d L p i n Z hgood hZ

  have hU : ∀ (x : Torus d L) (G : Law (Spin (Torus d L))),
      Integrable (fun σ => Z σ x) (replicas G).toMeasure :=
    fun x G => (hgood ∅ n (fun σ => Z σ x) (hZ x)).1 G
  have hV : ∀ x : Torus d L,
      Integrable (fun ω => ppInner (fun σ => Z σ x) (ppLaw p i ∅ ω)) (ambient d L) :=
    fun x => (hgood ∅ n (fun σ => Z σ x) (hZ x)).2

  have hfun : (fun ω => ppInner (fun σ => Parisi.mean (Z σ)) (ppLaw p i ∅ ω)) =
      fun ω => (∑ x, ppInner (fun σ => Z σ x) (ppLaw p i ∅ ω)) /
        (Fintype.card (Torus d L) : ℝ) :=
    funext fun ω => ppInner_mean Z (ppLaw p i ∅ ω) (fun x => hU x (ppLaw p i ∅ ω))

  have hstep : expect p i ∅ (fun σ => Parisi.mean (Z σ)) =
      (∑ x, expect p i ∅ (fun σ => Z σ x)) / (Fintype.card (Torus d L) : ℝ) := by
    show (∫ ω, ppInner (fun σ => Parisi.mean (Z σ)) (ppLaw p i ∅ ω) ∂(ambient d L)) =
      (∑ x, ∫ ω, ppInner (fun σ => Z σ x) (ppLaw p i ∅ ω) ∂(ambient d L)) /
        (Fintype.card (Torus d L) : ℝ)
    rw [hfun, MeasureTheory.integral_div,
      MeasureTheory.integral_finsetSum Finset.univ (fun x _ => hV x)]
  show (∑ x, expect p i ∅ (fun σ => Z σ x)) / (Fintype.card (Torus d L) : ℝ) =
    expect p i ∅ (fun σ => Parisi.mean (Z σ))
  exact hstep.symm

end Parisi.PinnedPairing.Proofs
