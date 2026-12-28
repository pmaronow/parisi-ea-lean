module
public import Parisi.GibbsSpecification.Statements.Projection
public import Mathlib.Probability.Independence.InfinitePi

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory ProbabilityTheory

private theorem gsScale_measurable {d : Dim} (p : Parameters) (j : Option (Axis d)) :
    Measurable (gsScale p d j) := by
  cases j with
  | none => exact measurable_id
  | some _ => exact measurable_id.div_const _

private theorem gsColumn_isProb {d : Dim} {V : Type} [AddCommGroup V] (p : Parameters)
    (e : Axis d → V) (a : SpinGlass.Bond V ⊕ V) :
    IsProbabilityMeasure (gsColumn p e a) := by
  unfold gsColumn
  infer_instance

private theorem gsPublicColumn_isProb {d : Dim} (p : Parameters) (j : Option (Axis d)) :
    IsProbabilityMeasure (gsPublicColumn p d j) := by
  unfold gsPublicColumn
  infer_instance

private theorem gsRead_law {d : Dim} {V : Type} [AddCommGroup V] (p : Parameters)
    (e : Axis d → V) (h : gsDirections e)
    (hInj : Function.Injective (gsPick e h))
    (hRead : ∀ (w : SpinGlass.Disorder V) (x : V) (j : Option (Axis d)),
      gsRead p e w x j = gsScale p d j (w (gsPick e h (x, j))))
    (hRes : ∀ a : V × Option (Axis d),
      (gsColumn p e (gsPick e h a)).map (gsScale p d a.2) = gsPublicColumn p d a.2) :
    (SpinGlass.disorderLaw (gsK e) p.t p.γ).map (gsRead p e) = (disorder p d V).toMeasure := by
  have hcol : ∀ a : V × Option (Axis d), IsProbabilityMeasure (gsColumn p e (gsPick e h a)) :=
    fun a => gsColumn_isProb p e _
  have hcolAll : ∀ a : SpinGlass.Bond V ⊕ V, IsProbabilityMeasure (gsColumn p e a) :=
    fun a => gsColumn_isProb p e a
  have hpub : ∀ j : Option (Axis d), IsProbabilityMeasure (gsPublicColumn p d j) :=
    fun j => gsPublicColumn_isProb p j
  have hlaw : SpinGlass.disorderLaw (gsK e) p.t p.γ = Measure.infinitePi (gsColumn p e) := rfl
  have hdis : (disorder p d V).toMeasure =
      Measure.infinitePi (fun _ : V => Measure.infinitePi (gsPublicColumn p d)) := rfl
  have hR : Measurable
      (fun (w : SpinGlass.Disorder V) (a : V × Option (Axis d)) => w (gsPick e h a)) :=
    measurable_pi_iff.mpr fun a => measurable_pi_apply (gsPick e h a)
  have hG : Measurable
      (fun (f : V × Option (Axis d) → ℝ) (a : V × Option (Axis d)) => gsScale p d a.2 (f a)) :=
    measurable_pi_iff.mpr fun a : V × Option (Axis d) =>
      (gsScale_measurable p a.2).comp (measurable_pi_apply a)
  have hfun : gsRead p e = (MeasurableEquiv.curry V (Option (Axis d)) ℝ) ∘
      ((fun (f : V × Option (Axis d) → ℝ) (a : V × Option (Axis d)) => gsScale p d a.2 (f a)) ∘
        (fun (w : SpinGlass.Disorder V) (a : V × Option (Axis d)) => w (gsPick e h a))) := by
    funext w x j
    exact hRead w x j
  have h1 : (Measure.infinitePi fun a : V × Option (Axis d) => gsColumn p e (gsPick e h a)).map
      (fun (f : V × Option (Axis d) → ℝ) (a : V × Option (Axis d)) => gsScale p d a.2 (f a)) =
      Measure.infinitePi fun a : V × Option (Axis d) => gsPublicColumn p d a.2 := by
    refine (Measure.infinitePi_map_pi (fun a : V × Option (Axis d) => gsColumn p e (gsPick e h a))
      (fun a : V × Option (Axis d) => gsScale_measurable p a.2)).trans ?_
    congr 1
    funext a
    exact hRes a
  have h2 : (Measure.infinitePi fun a : V × Option (Axis d) => gsPublicColumn p d a.2).map
      (MeasurableEquiv.curry V (Option (Axis d)) ℝ) =
      Measure.infinitePi fun _ : V => Measure.infinitePi (gsPublicColumn p d) :=
    Measure.infinitePi_map_curry (fun _ j => gsPublicColumn p d j)
      (hμ := fun _ j => gsPublicColumn_isProb p j)
  rw [hlaw, hdis, hfun,
    ← Measure.map_map (MeasurableEquiv.curry V (Option (Axis d)) ℝ).measurable (hG.comp hR),
    ← Measure.map_map hG hR, Measure.map_infinitePi_infinitePi_of_inj hInj, h1, h2]

public theorem GSProduct : Parisi.GSProductStatement := by
  unfold Parisi.GSProductStatement
  intro hIdx hDisp hVar hRes p d V _ e h
  obtain ⟨hInj, hRead⟩ := hIdx p d V e h
  exact gsRead_law p e h hInj hRead (fun a => hRes hDisp hVar p d V e h a)

end Parisi.GibbsSpecification.Proofs
