module
public import Parisi.PeriodicCompactness.Statements.Coordinates
public import Mathlib.Probability.Independence.InfinitePi

namespace Parisi.PeriodicCompactness.Proofs

open MeasureTheory ProbabilityTheory

private lemma measurable_pcScale_aux (p : Parameters) (d : Dim) (j : Option (Axis d)) :
    Measurable (pcScale p d j) := by
  cases j with
  | none => exact measurable_id
  | some i => exact measurable_id.div_const _

private lemma pcGroup_flat_map (p : Parameters) (d : Dim) (V I : Type) (v : I → NNReal)
    (e : V × Option (Axis d) → I) (he : Function.Injective e)
    (hv : ∀ x j, (gaussianReal 0 (v (e (x, j)))).map (pcScale p d j) =
      gaussianReal 0 (match j with | none => p.γ.toNNReal | some _ => 1)) :
    (Measure.infinitePi (fun i => gaussianReal 0 (v i))).map
        (fun ω x j => pcScale p d j (ω (e (x, j)))) =
      (Measure.infinitePi fun _ : V => Measure.infinitePi fun j : Option (Axis d) =>
        gaussianReal 0 (match j with | none => p.γ.toNNReal | some _ => 1)) := by

  have hR : Measurable (fun ω : I → ℝ => fun b : V × Option (Axis d) => ω (e b)) :=
    Measurable.of_eval fun b : V × Option (Axis d) => measurable_pi_apply (e b)

  have hS : Measurable (fun z : V × Option (Axis d) → ℝ =>
      fun b : V × Option (Axis d) => pcScale p d b.2 (z b)) :=
    Measurable.of_eval fun b : V × Option (Axis d) =>
      (measurable_pcScale_aux p d b.2).comp (measurable_pi_apply b)

  have hC : Measurable (MeasurableEquiv.curry V (Option (Axis d)) ℝ) :=
    (MeasurableEquiv.curry V (Option (Axis d)) ℝ).measurable
  have h1 : (Measure.infinitePi (fun i => gaussianReal 0 (v i))).map
      (fun (ω : I → ℝ) (b : V × Option (Axis d)) => ω (e b)) =
      Measure.infinitePi (fun b : V × Option (Axis d) => gaussianReal 0 (v (e b))) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun i => gaussianReal 0 (v i)) he
  have h2 : (Measure.infinitePi (fun b : V × Option (Axis d) => gaussianReal 0 (v (e b)))).map
      (fun (z : V × Option (Axis d) → ℝ) (b : V × Option (Axis d)) => pcScale p d b.2 (z b)) =
      Measure.infinitePi (fun b : V × Option (Axis d) =>
        gaussianReal 0 (match b.2 with | none => p.γ.toNNReal | some _ => 1)) := by
    rw [Measure.infinitePi_map_pi _ (f := fun (b : V × Option (Axis d)) (a : ℝ) =>
      pcScale p d b.2 a) (fun b => measurable_pcScale_aux p d b.2)]
    congr 1
    funext b
    exact hv b.1 b.2
  have h3 : (Measure.infinitePi (fun b : V × Option (Axis d) =>
      gaussianReal 0 (match b.2 with | none => p.γ.toNNReal | some _ => 1))).map
      (MeasurableEquiv.curry V (Option (Axis d)) ℝ) =
      Measure.infinitePi (fun _ : V => Measure.infinitePi fun j : Option (Axis d) =>
        gaussianReal 0 (match j with | none => p.γ.toNNReal | some _ => 1)) :=
    Measure.infinitePi_map_curry (fun (_ : V) (j : Option (Axis d)) =>
      gaussianReal 0 (match j with | none => p.γ.toNNReal | some _ => 1))

  have hfun : (fun (ω : I → ℝ) (x : V) (j : Option (Axis d)) => pcScale p d j (ω (e (x, j)))) =
      (MeasurableEquiv.curry V (Option (Axis d)) ℝ) ∘
        ((fun (z : V × Option (Axis d) → ℝ) (b : V × Option (Axis d)) => pcScale p d b.2 (z b)) ∘
          (fun (ω : I → ℝ) (b : V × Option (Axis d)) => ω (e b))) := rfl
  rw [hfun, ← Measure.map_map hC (hS.comp hR), ← Measure.map_map hS hR, h1, h2, h3]

public theorem pcGroupLaw : Parisi.pcGroupLawStatement := by
  unfold Parisi.pcGroupLawStatement
  intro p d V I v e he hv
  exact pcGroup_flat_map p d V I v e he hv

end Parisi.PeriodicCompactness.Proofs
