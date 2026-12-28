module
public import Parisi.SiteSwap.Statements.Sampling

namespace Parisi.SiteSwap.Proofs

open MeasureTheory

section Cylinder

variable {d : Parisi.Dim} {L : Parisi.Side}

private def padStream (n : ℕ) (v : Fin n → Parisi.Spin (Parisi.Torus d L)) :
    Parisi.Spatial.Config d L :=
  fun i => if h : i < n then v ⟨i, h⟩ else fun _ => true

private lemma measurable_first (n : ℕ) :
    Measurable (fun σ : Parisi.Spatial.Config d L => fun i : Fin n => σ i.val) := by
  exact Measurable.of_eval fun i : Fin n => measurable_pi_apply (i : ℕ)

private lemma eq_pad_first (n : ℕ) (F : Parisi.Spatial.Test d L)
    (hF : Parisi.Spatial.First n F) (σ : Parisi.Spatial.Config d L) :
    F σ = F (padStream n (fun i : Fin n => σ i.val)) := by
  apply hF
  intro i hi
  simp [padStream, hi]

private lemma first_eq_comp (n : ℕ) (F : Parisi.Spatial.Test d L)
    (hF : Parisi.Spatial.First n F) :
    F = (fun v : Fin n → Parisi.Spin (Parisi.Torus d L) => F (padStream n v)) ∘
      (fun σ : Parisi.Spatial.Config d L => fun i : Fin n => σ i.val) := by
  funext σ
  exact eq_pad_first n F hF σ

private lemma measurable_pad (n : ℕ) (F : Parisi.Spatial.Test d L) :
    Measurable (fun v : Fin n → Parisi.Spin (Parisi.Torus d L) => F (padStream n v)) :=
  Measurable.of_discrete

private lemma integrable_pad (n : ℕ) (F : Parisi.Spatial.Test d L)
    (ν : Parisi.Law (Parisi.Spatial.Config d L)) :
    Integrable (fun v : Fin n → Parisi.Spin (Parisi.Torus d L) => F (padStream n v))
      (ν.toMeasure.map (fun σ : Parisi.Spatial.Config d L => fun i : Fin n => σ i.val)) :=
  Integrable.of_finite

private lemma cylinder_of_first (n : ℕ) (F : Parisi.Spatial.Test d L)
    (hF : Parisi.Spatial.First n F) :
    Measurable F ∧ ∀ ν : Parisi.Law (Parisi.Spatial.Config d L), Integrable F ν.toMeasure := by
  have hP : Measurable (fun σ : Parisi.Spatial.Config d L => fun i : Fin n => σ i.val) :=
    measurable_first (d := d) (L := L) n
  have hG : Measurable (fun v : Fin n → Parisi.Spin (Parisi.Torus d L) => F (padStream n v)) :=
    measurable_pad (d := d) (L := L) n F
  have hEq := first_eq_comp n F hF
  refine ⟨?_, fun ν => ?_⟩
  · rw [hEq]
    exact hG.comp hP
  · rw [hEq]
    exact (integrable_pad n F ν).comp_measurable hP

end Cylinder

public theorem siteSwapCylinder : Parisi.siteSwapCylinderStatement := by
  unfold Parisi.siteSwapCylinderStatement
  intro d L n F hF
  exact cylinder_of_first n F hF

end Parisi.SiteSwap.Proofs
