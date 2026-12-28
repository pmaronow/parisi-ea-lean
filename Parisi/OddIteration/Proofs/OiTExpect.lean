module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open MeasureTheory

private theorem lin_of {d : Parisi.Dim} {L : Parisi.Side}
    (hI : Parisi.oiIntegrableStatement)
    (G : Parisi.Spatial.Env d L → Parisi.Law (Parisi.Spin (Parisi.Torus d L)))
    (hG : Measurable G) (n : ℕ) (f g : Parisi.Spatial.Test d L) (a : ℝ)
    (hf : Parisi.Spatial.First n f) (hg : Parisi.Spatial.First n g) :
    ∫ ω, ∫ σ, (a * f σ + g σ) ∂(Parisi.replicas (G ω)).toMeasure ∂Parisi.Spatial.ambient d L =
      a * ∫ ω, ∫ σ, f σ ∂(Parisi.replicas (G ω)).toMeasure ∂Parisi.Spatial.ambient d L +
        ∫ ω, ∫ σ, g σ ∂(Parisi.replicas (G ω)).toMeasure ∂Parisi.Spatial.ambient d L := by
  have hf' := hI d L n f hf
  have hg' := hI d L n g hg
  have inner : ∀ ω, ∫ σ, (a * f σ + g σ) ∂(Parisi.replicas (G ω)).toMeasure =
      a * ∫ σ, f σ ∂(Parisi.replicas (G ω)).toMeasure +
        ∫ σ, g σ ∂(Parisi.replicas (G ω)).toMeasure := by
    intro ω
    rw [integral_add ((hf'.1 (G ω)).const_mul a) (hg'.1 (G ω)), integral_const_mul]
  simp only [inner]
  rw [integral_add ((hf'.2 G hG).const_mul a) (hg'.2 G hG), integral_const_mul]

private theorem dom_of {d : Parisi.Dim} {L : Parisi.Side}
    (hI : Parisi.oiIntegrableStatement)
    (G : Parisi.Spatial.Env d L → Parisi.Law (Parisi.Spin (Parisi.Torus d L)))
    (hG : Measurable G) (n : ℕ) (f g : Parisi.Spatial.Test d L)
    (hf : Parisi.Spatial.First n f) (hg : Parisi.Spatial.First n g)
    (hfg : ∀ σ, |f σ| ≤ g σ) :
    |∫ ω, ∫ σ, f σ ∂(Parisi.replicas (G ω)).toMeasure ∂Parisi.Spatial.ambient d L| ≤
      ∫ ω, ∫ σ, g σ ∂(Parisi.replicas (G ω)).toMeasure ∂Parisi.Spatial.ambient d L := by
  have hf' := hI d L n f hf
  have hg' := hI d L n g hg
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg'.2 G hG) (ae_of_all _ fun ω => ?_)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (hf'.1 (G ω)).norm (hg'.1 (G ω)) ?_
  intro σ
  show ‖f σ‖ ≤ g σ
  rw [Real.norm_eq_abs]
  exact hfg σ

private theorem const_of (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (i : Parisi.Spatial.System) (B : Finset (Parisi.Torus d L)) (a : ℝ) :
    Parisi.Spatial.expect p i B (fun _ => a) = a := by
  have : IsProbabilityMeasure (Parisi.Spatial.ambient d L) := by
    unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
    infer_instance
  unfold Parisi.Spatial.expect Parisi.Spatial.markedAverage
  simp

public theorem OiTExpect : Parisi.oiTExpectStatement := by
  unfold Parisi.oiTExpectStatement
  intro hI
  refine ⟨?_, ?_, ?_⟩
  · unfold Parisi.oiExpectLinStatement
    intro p d L hA i B n f g a hf hg
    obtain ⟨-, -, -, -, -, hK, -, -⟩ := hA
    have hm := (hK (Parisi.torusK d L) (Parisi.Spatial.amp d L i ∅) B).1
    unfold Parisi.Spatial.expect Parisi.Spatial.markedAverage
    exact lin_of hI _ hm n f g a hf hg
  · unfold Parisi.oiExpectDomStatement
    intro p d L hA i B n f g hf hg hfg
    obtain ⟨-, -, -, -, -, hK, -, -⟩ := hA
    have hm := (hK (Parisi.torusK d L) (Parisi.Spatial.amp d L i ∅) B).1
    unfold Parisi.Spatial.expect Parisi.Spatial.markedAverage
    exact dom_of hI _ hm n f g hf hg hfg
  · unfold Parisi.oiExpectConstStatement
    intro p d L _ i B a
    exact const_of p d L i B a

end Parisi.OddIteration.Proofs
