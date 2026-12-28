module
public import Parisi.FiniteRecursion.Statements.Rows
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.Pi

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory ProbabilityTheory Set
open Parisi.Cascade Parisi.FiniteRecursion

variable {r n : ℕ}

private def cylSet (a : Labels r n) (s : Used a → Set ℝ) (i : Fin r)
    (β : Branches (i.val + 1)) : Set ℝ :=
  if h : β ∈ seen a i then s ⟨i, ⟨β, h⟩⟩ else univ

private lemma pick_measurable (a : Labels r n) : Measurable (pick a) := by
  refine Measurable.of_eval fun u => ?_
  exact (measurable_pi_apply u.2.val).comp (measurable_pi_apply u.1)

private lemma markLaw_toMeasure :
    (markLaw (normals r)).toMeasure =
      Measure.infinitePi fun i : Fin r =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => gaussianReal 0 1 := rfl

private lemma iid_toMeasure (I : Type) :
    (Parisi.iid I).toMeasure = Measure.infinitePi fun _ : I => gaussianReal 0 1 := rfl

private lemma cylSet_measurable (a : Labels r n) (s : Used a → Set ℝ)
    (hs : ∀ u, MeasurableSet (s u)) (i : Fin r) (β : Branches (i.val + 1)) :
    MeasurableSet (cylSet a s i β) := by
  unfold cylSet
  split_ifs with h
  · exact hs _
  · exact MeasurableSet.univ

private lemma seen_set_measurable (a : Labels r n) (s : Used a → Set ℝ)
    (hs : ∀ u, MeasurableSet (s u)) (i : Fin r) :
    MeasurableSet (Set.pi (↑(seen a i)) (cylSet a s i)) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun β _ => cylSet_measurable a s hs i β

private lemma pick_preimage (a : Labels r n) (s : Used a → Set ℝ) :
    pick a ⁻¹' Set.pi univ s = Set.pi (↑(Finset.univ : Finset (Fin r)))
      (fun i => Set.pi (↑(seen a i)) (cylSet a s i)) := by
  ext z
  constructor
  · intro H
    refine Set.mem_pi.mpr fun i _ => Set.mem_pi.mpr fun β hβ => ?_
    have hβ' : β ∈ seen a i := Finset.mem_coe.mp hβ
    have h1 := Set.mem_pi.mp H ⟨i, ⟨β, hβ'⟩⟩ (Set.mem_univ _)
    simpa [pick, cylSet, hβ'] using h1
  · intro H
    show pick a z ∈ Set.pi univ s
    refine Set.mem_pi.mpr fun u _ => ?_
    have h1 := Set.mem_pi.mp (Set.mem_pi.mp H u.1 (Finset.mem_coe.mpr (Finset.mem_univ _)))
      u.2.val (Finset.mem_coe.mpr u.2.property)
    simpa [pick, cylSet, u.2.property] using h1

private lemma inner_cyl (a : Labels r n) (s : Used a → Set ℝ)
    (hs : ∀ u, MeasurableSet (s u)) (i : Fin r) :
    Measure.infinitePi (fun _ : Branches (i.val + 1) => gaussianReal 0 1)
      (Set.pi (↑(seen a i)) (cylSet a s i)) =
      ∏ x : ↥(seen a i), gaussianReal 0 1 (s ⟨i, x⟩) := by
  rw [Measure.infinitePi_pi _ (fun β _ => cylSet_measurable a s hs i β)]
  refine (Finset.prod_coe_sort (seen a i)
    (fun β => gaussianReal 0 1 (cylSet a s i β))).symm.trans ?_
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [cylSet, x.2]

private lemma cyl_measure (a : Labels r n) (s : Used a → Set ℝ)
    (hs : ∀ u, MeasurableSet (s u)) :
    (markLaw (normals r)).toMeasure (pick a ⁻¹' Set.pi univ s) =
      ∏ u, gaussianReal 0 1 (s u) := by
  rw [pick_preimage, markLaw_toMeasure,
    Measure.infinitePi_pi _ (fun i _ => seen_set_measurable a s hs i)]
  simp only [inner_cyl a s hs]
  exact (Fintype.prod_sigma (fun u => gaussianReal 0 1 (s u))).symm

public theorem Pick : Parisi.FiniteRecursion.PickStatement := by
  unfold Parisi.FiniteRecursion.PickStatement
  intro r n a
  refine ⟨pick_measurable a, ?_⟩
  rw [iid_toMeasure, Measure.infinitePi_eq_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (pick_measurable a)
    (MeasurableSet.pi (Set.to_countable _) fun u _ => hs u)]
  exact cyl_measure a s hs

end Parisi.FiniteRecursion.Proofs
