module
public import Parisi.HilbertRepresentation.Assembly.Triangle
public import Parisi.HilbertRepresentation.Assembly.Sampling
public import Parisi.HilbertRepresentation.Statements.Representation
public import Parisi.Packages.Interface

public section
open MeasureTheory OverlapPaper
open scoped RealInnerProductSpace
namespace Parisi
open Contracts

theorem hrBallEntries : HrBallEntriesStatement := by
  intro p
  funext i j
  change completeArray (ballOverlapArray p.2) i j =
    if i = j then (1 : ℝ) else ⟪(p.2 i).val, (p.2 j).val⟫
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right h.ne]
    exact completeArray_of_lt _ h
  · rw [ite_eq_left rfl, completeArray_self]
  · rw [ite_eq_right h.ne']
    exact (completeArray_of_gt _ h).trans (real_inner_comm _ _)

theorem hrBallWitness_of_adapter (hp : HrProjectionStatement) (ht : HrTriangleStatement)
    (ha : HrDSAdapterStatement) (he : HrBallEntriesStatement) : HrBallWitnessStatement := by
  intro P hg hd
  obtain ⟨hs, hx, hr⟩ := ht P hg hd
  obtain ⟨Λ, hΛ⟩ := ha hp.2.2 P hs hx hr
  refine ⟨Λ, ?_⟩
  rw [← funext he]
  exact hΛ

theorem hrRepresentation_of_witness (hw : HrBallWitnessStatement) (hs : HrSamplingStatement)
    (hrep : Measurable (replicas (X := Hilbert))) : HilbertRepresentationStatement := by
  intro P hg hd
  obtain ⟨Λ, hΛ⟩ := hw P hg hd
  obtain ⟨hb, he⟩ := (hs hrep).2.2.2 Λ
  exact ⟨hrDirecting Λ, hb, he.trans hΛ⟩

theorem hilbertRepresentationPackage_of_witness (hw : HrBallWitnessStatement)
    (hs : HrSamplingStatement) : HilbertRepresentationPackageStatement := by
  intro _ hrep
  exact hrRepresentation_of_witness hw hs (hrep.1 Hilbert).1

theorem hilbertRepresentationPackage_of_leaves (hm : HrMatrixStatement)
    (hx : HrExchangeStatement) (hs : HrSupportStatement) (hb : HrBindStatement)
    (ha : HrDSAdapterStatement) : HilbertRepresentationPackageStatement :=
  hilbertRepresentationPackage_of_witness
    (hrBallWitness_of_adapter hrProjection (hrTriangle_of_leaves hm hx) ha hrBallEntries)
    (hrSampling_of_leaves hs hb)

end Parisi
