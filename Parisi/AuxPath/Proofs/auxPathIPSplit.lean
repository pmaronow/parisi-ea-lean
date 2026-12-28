module
public import Parisi.AuxPath.Statements.IPIndex
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ChildLabel

open MeasureTheory ProbabilityTheory

namespace Parisi.AuxPath.Proofs

abbrev ChildKey (n : ℕ) := ℕ × ℕ × AuxPath.IP.Prefix n

private theorem piCongrLeft_apply_comp {I J X : Type} [MeasurableSpace X] (e : J ≃ I)
    (z : I → X) (j : J) :
    (MeasurableEquiv.piCongrLeft (fun _ : J => X) e.symm) z j = z (e j) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : J => X) z (e j)
  simpa using h

private theorem reindex_mp {I J X : Type} [MeasurableSpace X] (μ : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (e : J ≃ I) :
    MeasurePreserving (fun g : I → X => fun j => g (e j))
      (Measure.infinitePi μ) (Measure.infinitePi fun j => μ (e j)) := by
  let g : (I → X) ≃ᵐ (J → X) := MeasurableEquiv.piCongrLeft (fun _ : J => X) e.symm
  have hfun : (fun z : I → X => fun j => z (e j)) = ⇑g := by
    funext z j
    exact (piCongrLeft_apply_comp e z j).symm
  have hsrc : ∀ i : I, e (e.symm i) = i := fun i => e.apply_symm_apply i
  have hmap : (Measure.infinitePi μ).map g = Measure.infinitePi fun j => μ (e j) := by
    have h := Measure.infinitePi_map_piCongrLeft (fun j : J => μ (e j)) e.symm
    simp only [hsrc] at h
    exact h
  rw [hfun]
  exact ⟨g.measurable, hmap⟩

private theorem flat_mp (r : ℕ) (m : Fin r → ℝ) :
    MeasurePreserving (fun w : Cascade.Forest r => fun v : AuxPath.IP.Prefix r => w v.1 v.2)
      (Cascade.forestLaw m).toMeasure
      (Measure.infinitePi fun v : AuxPath.IP.Prefix r => (Cascade.arrivals (m v.1)).toMeasure) := by
  let μ : (i : Fin r) → (_ : Cascade.Branches i.val) → Measure Cascade.Cloud :=
    fun i _ => (Cascade.arrivals (m i)).toMeasure
  let e := MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Cascade.Branches i.val) => Cascade.Cloud)
  exact ⟨e.symm.measurable, Measure.infinitePi_map_piCurry_symm μ⟩

private theorem nest_mp (r : ℕ) (m : Fin r → ℝ) :
    MeasurePreserving
      (fun g : AuxPath.IP.Prefix r → Cascade.Cloud =>
        fun (i : Fin r) (β : Cascade.Branches i.val) => g ⟨i, β⟩)
      (Measure.infinitePi fun v : AuxPath.IP.Prefix r => (Cascade.arrivals (m v.1)).toMeasure)
      (Cascade.forestLaw m).toMeasure := by
  let μ : (i : Fin r) → (_ : Cascade.Branches i.val) → Measure Cascade.Cloud :=
    fun i _ => (Cascade.arrivals (m i)).toMeasure
  let e := MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Cascade.Branches i.val) => Cascade.Cloud)
  exact ⟨e.measurable, Measure.infinitePi_map_piCurry μ⟩

private theorem rows_mp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → Y) (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (fun g : ℕ → ℕ → X => fun a b => f (g a b))
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => μ)
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) := by
  have hfm : Measurable f := hf.measurable
  have h1 : (Measure.infinitePi fun _ : ℕ => μ).map (fun x : ℕ → X => fun b => f (x b))
      = Measure.infinitePi fun _ : ℕ => ν := by
    have h := Measure.infinitePi_map_pi (fun _ : ℕ => μ) (f := fun _ : ℕ => f) (fun _ => hfm)
    have h' : Measure.infinitePi (fun _ : ℕ => μ.map f) = Measure.infinitePi fun _ : ℕ => ν := by
      rw [hf.map_eq]
    exact h.trans h'
  have h2 := Measure.infinitePi_map_pi (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => μ)
    (f := fun _ : ℕ => fun x : ℕ → X => fun b => f (x b))
    (fun _ => Measurable.of_eval (fun b => hfm.comp (measurable_pi_apply b)))
  have h3 : Measure.infinitePi (fun _ : ℕ =>
      (Measure.infinitePi fun _ : ℕ => μ).map (fun x : ℕ → X => fun b => f (x b)))
      = Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν := by
    simp only [h1]
  refine ⟨Measurable.of_eval (fun a => Measurable.of_eval (fun b =>
    hfm.comp ((measurable_pi_apply b).comp (measurable_pi_apply a)))), ?_⟩
  exact h2.trans h3

private theorem mp_target {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    {μa : Measure X} {μb μb' : Measure Y} (h : MeasurePreserving f μa μb) (hb : μb = μb') :
    MeasurePreserving f μa μb' := by
  subst hb
  exact h

private theorem separate_mp (n : ℕ) (m : Fin (n+1) → ℝ) :
    MeasurePreserving (fun g : Option (ChildKey n) → Cascade.Cloud => (g none, fun p => g (some p)))
      (Measure.infinitePi fun o : Option (ChildKey n) =>
        Option.elim o (Cascade.arrivals (m 0)).toMeasure
          (fun p : ChildKey n => (Cascade.arrivals (Fin.tail m p.2.2.1)).toMeasure))
      ((Cascade.arrivals (m 0)).toMeasure.prod
        (Measure.infinitePi fun p : ChildKey n => (Cascade.arrivals (Fin.tail m p.2.2.1)).toMeasure)) :=
  ⟨(measurable_pi_apply none).prodMk (Measurable.of_eval fun p => measurable_pi_apply (some p)),
    OAI.IsingPerceptron.infinitePi_option_split (Cascade.arrivals (m 0)).toMeasure
      (fun p : ChildKey n => (Cascade.arrivals (Fin.tail m p.2.2.1)).toMeasure)⟩

private theorem group_mp (n : ℕ) (m : Fin (n+1) → ℝ) :
    MeasurePreserving (fun g : ChildKey n → Cascade.Cloud => fun (a b : ℕ) (v : AuxPath.IP.Prefix n) => g (a, b, v))
      (Measure.infinitePi fun p : ChildKey n => (Cascade.arrivals (Fin.tail m p.2.2.1)).toMeasure)
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
        Measure.infinitePi fun v : AuxPath.IP.Prefix n => (Cascade.arrivals (Fin.tail m v.1)).toMeasure) :=
  ⟨Measurable.of_eval (fun a => Measurable.of_eval (fun b =>
      Measurable.of_eval (fun v => measurable_pi_apply (a, b, v)))),
    OAI.IsingPerceptron.infinitePi_triple_curry
      (fun (_ _ : ℕ) (v : AuxPath.IP.Prefix n) => (Cascade.arrivals (Fin.tail m v.1)).toMeasure)⟩

public theorem auxPathIPSplit : Parisi.auxPathIPSplitStatement := by
  intro hnodes n m
  have hb : Function.Bijective (AuxPath.IP.nodeIndex n) := hnodes n
  let e : Option (ChildKey n) ≃ AuxPath.IP.Prefix (n+1) := Equiv.ofBijective _ hb
  have hfam : (Measure.infinitePi fun o : Option (ChildKey n) =>
        (Cascade.arrivals (m (e o).1)).toMeasure)
      = Measure.infinitePi fun o : Option (ChildKey n) =>
          Option.elim o (Cascade.arrivals (m 0)).toMeasure
            (fun p : ChildKey n => (Cascade.arrivals (Fin.tail m p.2.2.1)).toMeasure) := by
    congr 1
    funext o
    cases o <;> rfl
  have hF := flat_mp (n+1) m
  have hR := mp_target
    (reindex_mp (fun v : AuxPath.IP.Prefix (n+1) => (Cascade.arrivals (m v.1)).toMeasure) e) hfam
  have hS := separate_mp n m
  have hNest := rows_mp (Measure.infinitePi fun v : AuxPath.IP.Prefix n =>
      (Cascade.arrivals (Fin.tail m v.1)).toMeasure) (Cascade.forestLaw (Fin.tail m)).toMeasure
    (fun x : AuxPath.IP.Prefix n → Cascade.Cloud => fun (i : Fin n) (β : Cascade.Branches i.val) => x ⟨i, β⟩)
    (nest_mp n (Fin.tail m))
  have hCh := hNest.comp (group_mp n m)
  have hPI : IsProbabilityMeasure (Measure.infinitePi fun p : ChildKey n =>
      (Cascade.arrivals (Fin.tail m p.2.2.1)).toMeasure) := by
    infer_instance
  have hTot := ((MeasurePreserving.id (Cascade.arrivals (m 0)).toMeasure).prod hCh).comp
    (hS.comp (hR.comp hF))
  exact hTot

end Parisi.AuxPath.Proofs
