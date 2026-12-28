module
public import Parisi.Quenched.Statements.Replica
public import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory

namespace Parisi

private theorem replicas_toMeasure_eq {X : Type} [MeasurableSpace X] (G : Law X) :
    (replicas G).toMeasure = Measure.infinitePi fun _ : ℕ => G.toMeasure := rfl

private theorem map_reindex {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n : ℕ} (e : Fin n × ℕ → ℕ) (he : Function.Injective e) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun σ p => σ (e p)) =
      Measure.infinitePi fun _ : Fin n × ℕ => μ :=
  Measure.map_infinitePi_infinitePi_of_inj (Ω := fun _ : ℕ => X)
    (P := fun _ : ℕ => μ) (f := e) he

private theorem measurable_reindex {X : Type} [MeasurableSpace X] {n : ℕ}
    (e : Fin n × ℕ → ℕ) :
    Measurable (fun σ : ℕ → X => fun p : Fin n × ℕ => σ (e p)) :=
  measurable_pi_iff.mpr fun p => measurable_pi_apply (e p)

private theorem map_curry_infinitePi {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : Fin n × ℕ => μ).map (MeasurableEquiv.curry (Fin n) ℕ X) =
      Measure.pi fun _ : Fin n => Measure.infinitePi fun _ : ℕ => μ := by
  have h2 := Measure.infinitePi_map_curry (mX := ‹MeasurableSpace X›)
    (fun (_ : Fin n) (_ : ℕ) => μ)
  rw [h2]
  exact Measure.infinitePi_eq_pi (μ := fun _ : Fin n => Measure.infinitePi fun _ : ℕ => μ)

public theorem QuenchedReindex : Parisi.QuenchedReindexStatement := by
  intro X _ G n e he
  have hC : Measurable (MeasurableEquiv.curry (Fin n) ℕ X) :=
    (MeasurableEquiv.curry (Fin n) ℕ X).measurable
  have hU := measurable_reindex (X := X) e
  have hfun : quenchedRows (X := X) e =
      (MeasurableEquiv.curry (Fin n) ℕ X) ∘ (fun σ : ℕ → X => fun p : Fin n × ℕ => σ (e p)) :=
    rfl
  rw [hfun, replicas_toMeasure_eq]
  refine ⟨hC.comp hU, ?_⟩
  rw [← Measure.map_map hC hU, map_reindex G.toMeasure e he, map_curry_infinitePi G.toMeasure n]

end Parisi

namespace Parisi.Quenched.Proofs

public theorem QuenchedReindex : Parisi.QuenchedReindexStatement :=
  Parisi.QuenchedReindex

end Parisi.Quenched.Proofs
