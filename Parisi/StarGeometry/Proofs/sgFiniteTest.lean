module
public import Parisi.StarGeometry.Statements.Sampling

namespace Parisi.StarGeometry.Proofs

open MeasureTheory

variable {d : Dim} {L : Side}

private def sgProj (n : ℕ) (σ : Parisi.Spatial.Config d L) :
    Fin n → Parisi.Spin (Parisi.Torus d L) :=
  fun i => σ i.val

private lemma sg_agree (n : ℕ) (σ : Parisi.Spatial.Config d L) :
    ∀ i < n, σ i = Parisi.Spatial.fill n (sgProj n σ) i := by
  intro i hi
  simp [Parisi.Spatial.fill, sgProj, hi]

private lemma sg_first_eq {n : ℕ} {F : Parisi.Spatial.Test d L}
    (hF : Parisi.Spatial.First n F) (σ : Parisi.Spatial.Config d L) :
    F σ = F (Parisi.Spatial.fill n (sgProj n σ)) :=
  hF σ _ (sg_agree n σ)

private lemma sg_measurable_proj (n : ℕ) :
    Measurable (sgProj (d := d) (L := L) n) :=
  Measurable.of_eval (fun i : Fin n => measurable_pi_apply (i : ℕ))

private lemma sg_measurable_finite (n : ℕ) (G : (Fin n → Parisi.Spin (Parisi.Torus d L)) → ℝ) :
    Measurable G :=
  measurable_of_countable G

private lemma sg_bound (n : ℕ) (F : Parisi.Spatial.Test d L) (σ : Parisi.Spatial.Config d L)
    (hF : Parisi.Spatial.First n F) :
    |F σ| ≤ ∑ s : Fin n → Parisi.Spin (Parisi.Torus d L), |F (Parisi.Spatial.fill n s)| := by
  rw [sg_first_eq hF σ]
  exact Finset.single_le_sum (f := fun s : Fin n → Parisi.Spin (Parisi.Torus d L) =>
    |F (Parisi.Spatial.fill n s)|) (fun s _ => abs_nonneg _) (Finset.mem_univ _)

public theorem sgFiniteTest : Parisi.sgFiniteTestStatement := by
  unfold Parisi.sgFiniteTestStatement
  intro d L n F hF
  have hfun : F = fun σ => F (Parisi.Spatial.fill n (sgProj n σ)) :=
    funext (sg_first_eq hF)
  have hmeas : Measurable (fun σ : Parisi.Spatial.Config d L =>
      F (Parisi.Spatial.fill n (sgProj n σ))) :=
    (sg_measurable_finite n (fun s => F (Parisi.Spatial.fill n s))).comp
      (sg_measurable_proj n)
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hmeas
  · exact ⟨∑ s : Fin n → Parisi.Spin (Parisi.Torus d L), |F (Parisi.Spatial.fill n s)|,
      fun σ => sg_bound n F σ hF⟩

end Parisi.StarGeometry.Proofs
