module
public import Parisi.PinProducts.Statements.Integration

namespace Parisi.PinProducts.Proofs

open Parisi

private lemma factor_idle_one (p : Parameters) (d : Dim) (x : ℝ) :
    PP.factor p d PP.Tag.idle x = 1 := by
  simp [PP.factor, PP.intercept, PP.scaled]

private lemma weight_congr_of_idle {I : Type} [Fintype I] (p : Parameters) (d : Dim)
    (w : I → PP.Tag) (S : Finset I) (hidle : ∀ c, c ∉ S → w c = PP.Tag.idle)
    (z u : I → ℝ) (hzu : ∀ c ∈ S, z c = u c) :
    PP.weight p d w z = PP.weight p d w u := by
  unfold PP.weight
  apply Finset.prod_congr rfl
  intro c _
  by_cases h : c ∈ S
  · rw [hzu c h]
  · rw [hidle c h]
    simp only [factor_idle_one]

private lemma tilt_congr_of_zero {I : Type} [Fintype I] (p : Parameters) (d : Dim)
    (a : I → ℝ) (S : Finset I) (hzero : ∀ c, c ∉ S → a c = 0)
    (z u : I → ℝ) (hzu : ∀ c ∈ S, z c = u c) :
    PP.tilt p d a z = PP.tilt p d a u := by
  unfold PP.tilt
  apply Finset.prod_congr rfl
  intro c _
  by_cases h : c ∈ S
  · rw [hzu c h]
  · rw [hzero c h]
    simp

private lemma measurable_tilt {I : Type} [Fintype I] (p : Parameters) (d : Dim)
    (a : I → ℝ) : Measurable (PP.tilt p d a) := by
  unfold PP.tilt
  refine Finset.measurable_prod Finset.univ (fun c _ => ?_)
  have hc : Measurable fun z : I → ℝ => z c := measurable_pi_apply c
  have h1 : Measurable fun z : I → ℝ => Real.sqrt (PP.v p d) * z c :=
    measurable_const.mul hc
  have h2 : Measurable fun z : I → ℝ => a c * (Real.sqrt (PP.v p d) * z c) :=
    measurable_const.mul h1
  exact h2.exp

private lemma slope_zero_off_incident {d : Dim} {L : Side} {j : ℕ}
    (B : Finset (Torus d L)) (D : Fin j → Finset (Torus d L))
    (σ : Fin j → Spin (Torus d L)) (c : Features (Torus d L))
    (hc : c ∉ Spatial.incident B) : PP.slope B D σ c = 0 := by
  unfold PP.slope
  apply Finset.sum_eq_zero
  intro l _
  simp [PP.delta, hc]

public theorem PPIncident : Parisi.PPIncidentStatement := by
  unfold Parisi.PPIncidentStatement Parisi.Spatial.incidentWeight
  intro p d L B w hmeas hidle
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · intro z u hzu
    exact weight_congr_of_idle p d w (Spatial.incident B) hidle z u hzu
  · intro j D σ
    refine ⟨hmeas.mul (measurable_tilt p d _), ?_⟩
    intro z u hzu
    have h1 := weight_congr_of_idle p d w (Spatial.incident B) hidle z u hzu
    have h2 := tilt_congr_of_zero p d (PP.slope B D σ) (Spatial.incident B)
      (fun c hc => slope_zero_off_incident B D σ c hc) z u hzu
    simp only [h1, h2]

end Parisi.PinProducts.Proofs
