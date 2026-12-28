module
public import Parisi.PoissonWeights.Statements.Forest

public section
open MeasureTheory OAI.IsingPerceptron
namespace Parisi.PoissonWeights
open Cascade

theorem flatten : FlattenStatement := by
  intro r m
  let μ := fun (i : Fin r) (_ : Branches i.val) => (arrivals (m i)).toMeasure
  let e := MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Branches i.val) => Cloud)
  exact ⟨⟨e.symm.measurable, Measure.infinitePi_map_piCurry_symm μ⟩,
    ⟨e.measurable, Measure.infinitePi_map_piCurry μ⟩⟩

theorem groupChildren : GroupChildrenStatement := by
  intro r m
  exact ⟨by fun_prop, infinitePi_triple_curry
    (fun (_ _ : ℕ) (v : Vertex r) => (arrivals (m v.1)).toMeasure)⟩

theorem splitForest_of_indices (hb : PlaceBijectiveStatement) (hp : ReindexPiStatement)
    (hf : FlattenStatement) (hs : SeparateRootStatement) (hg : GroupChildrenStatement)
    (hr : MapRowsStatement) : SplitForestStatement := by
  intro r m
  have h₁ := (hp _ _ _ (fun v : Vertex (r+1) => arrivals (m v.1)) (place r) (hb r)).comp
    (hf (r+1) m).1
  have h₂ := (hs r m).comp h₁
  have h₃ := (hr _ _ _ _ _ (hf r (Fin.tail m)).2).comp (hg r (Fin.tail m))
  have : IsProbabilityMeasure (Measure.infinitePi fun p : ChildIndex r =>
      (arrivals (Fin.tail m p.2.2.1)).toMeasure) := by infer_instance
  exact ((MeasurePreserving.id (arrivals (m 0)).toMeasure).prod h₃).comp h₂

theorem arrivalAdapter : ArrivalAdapterStatement := by
  intro a
  rfl

theorem packStep_of_split (hs : SplitForestStatement) (hr : MapRowsStatement)
    (ha : ArrivalAdapterStatement) : PackStepStatement := by
  intro r m b h₀ ih
  have hroot : MeasurePreserving id (arrivals (m 0)).toMeasure
      (labeledPoissonLaw (intensityComponents (powerIntensity (b 0)))) := by
    rw [h₀, ← ha]
    exact MeasurePreserving.id _
  have h := (hroot.prod (hr _ _ _ _ _ ih)).comp (hs r m)
  exact h

theorem packLaw_of_step (hs : PackStepStatement) : PackLawStatement := by
  intro r
  induction r with
  | zero =>
    intro m b _
    change MeasurePreserving (fun _ => (PUnit.unit : PUnit))
      (forestLaw m).toMeasure (Measure.dirac PUnit.unit)
    exact ⟨measurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  | succ r ih =>
    intro m b hb
    exact hs r m b (hb 0) (ih (Fin.tail m) (fun i => b (i+1)) (fun i => hb i.succ))

theorem packInverse_of_split (hj : JoinSplitStatement) (hs : SplitJoinStatement) :
    PackInverseStatement := by
  intro r
  induction r with
  | zero =>
    exact ⟨fun _ => Subsingleton.elim _ _,
      fun t => (show (PUnit.unit : PUnit) = t from Subsingleton.elim _ _)⟩
  | succ r ih =>
    constructor
    · intro ω
      rw [pack, unpack]
      exact (congrArg (joinForest r (rootCloud ω))
        (funext fun n => funext fun k => ih.1 (below ω n k))).trans (hj r ω)
    · intro t
      rw [unpack, pack]
      let f := fun n k => unpack r (t.2 n k)
      exact Prod.ext (hs r t.1 f).1 (by
        change (fun n k => pack r (below (joinForest r t.1 f) n k)) = t.2
        rw [(hs r t.1 f).2]
        exact funext fun n => funext fun k => ih.2 (t.2 n k))

theorem packEquiv_of_inverse (hi : PackInverseStatement) (hm : UnpackMeasurableStatement)
    (hp : PackLawStatement) : PackEquivStatement := by
  intro r
  have h := (hp r (fun _ => 0) (fun _ => 0) (fun _ => rfl)).measurable
  exact ⟨⟨⟨pack r, unpack r, (hi r).1, (hi r).2⟩, h, hm r⟩, rfl, rfl⟩

end Parisi.PoissonWeights
