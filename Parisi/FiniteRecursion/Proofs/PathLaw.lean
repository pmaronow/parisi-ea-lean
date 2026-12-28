module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.Cascade Parisi.FiniteRecursion

noncomputable section

private lemma map_reindex_infinitePi {I J : Type} (φ : I → J) (hφ : Function.Injective φ)
    (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] :
    (Measure.infinitePi μ).map (fun f : J → ℝ => fun i : I => f (φ i)) =
      Measure.infinitePi (fun i : I => μ (φ i)) := by
  have hF : Measurable (fun f : J → ℝ => fun i : I => f (φ i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (φ i)
  refine Measure.eq_infinitePi (fun i : I => μ (φ i)) fun s t ht => ?_
  classical
  have hset : (fun f : J → ℝ => fun i : I => f (φ i)) ⁻¹' Set.pi (s : Set I) t =
      Set.pi ((s.map ⟨φ, hφ⟩ : Finset J) : Set J) (Function.extend φ t fun _ => Set.univ) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      show f (φ i) ∈ Function.extend φ t (fun _ => Set.univ) (φ i)
      rw [hφ.extend_apply]
      exact h i hi
    · intro h i hi
      have h2 := h (φ i) (Finset.mem_map.2 ⟨i, hi, rfl⟩)
      rw [hφ.extend_apply] at h2
      exact h2
  have ht' : ∀ j ∈ s.map ⟨φ, hφ⟩, MeasurableSet (Function.extend φ t (fun _ => Set.univ) j) := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
    show MeasurableSet (Function.extend φ t (fun _ => Set.univ) (φ i))
    rw [hφ.extend_apply]
    exact ht i
  rw [Measure.map_apply hF (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hset,
    Measure.infinitePi_pi _ ht', Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  show μ (φ i) (Function.extend φ t (fun _ => Set.univ) (φ i)) = μ (φ i) (t i)
  rw [hφ.extend_apply]

private lemma pathMarks_measurable (r : ℕ) (α : Branches r) :
    Measurable (pathMarks (T := ℝ) α) :=
  Measurable.of_eval fun i => (measurable_pi_apply (child α i)).comp (measurable_pi_apply i)

private lemma flatten_normals (r : ℕ) :
    (Measure.infinitePi fun i : Fin r =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => gaussianReal 0 1).map
      (MeasurableEquiv.piCurry fun (i : Fin r) (_ : Branches (i.val + 1)) => ℝ).symm =
    Measure.infinitePi fun _ : (Σ i : Fin r, Branches (i.val + 1)) => gaussianReal 0 1 :=
  Measure.infinitePi_map_piCurry_symm (fun _ _ => gaussianReal 0 1)

public theorem PathLaw : Parisi.FiniteRecursion.PathLawStatement := by
  intro r α
  refine ⟨pathMarks_measurable r α, ?_⟩
  have hmu : (markLaw (normals r)).toMeasure =
      Measure.infinitePi fun i : Fin r =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => gaussianReal 0 1 := rfl
  have hcomp : pathMarks (T := ℝ) α =
      (fun g : (Σ i : Fin r, Branches (i.val + 1)) → ℝ => fun i : Fin r => g ⟨i, child α i⟩) ∘
        (MeasurableEquiv.piCurry fun (i : Fin r) (_ : Branches (i.val + 1)) => ℝ).symm :=
    rfl
  have hG : Measurable (fun g : (Σ i : Fin r, Branches (i.val + 1)) → ℝ =>
      fun i : Fin r => g ⟨i, child α i⟩) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hE : Measurable
      (MeasurableEquiv.piCurry fun (i : Fin r) (_ : Branches (i.val + 1)) => ℝ).symm :=
    (MeasurableEquiv.piCurry fun (i : Fin r) (_ : Branches (i.val + 1)) => ℝ).symm.measurable
  have hinj : Function.Injective (fun i : Fin r => (⟨i, child α i⟩ : Σ i : Fin r, Branches (i.val + 1))) :=
    fun i i' h => congrArg Sigma.fst h
  rw [hmu, hcomp, ← Measure.map_map hG hE, flatten_normals r]
  exact map_reindex_infinitePi _ hinj (fun _ => gaussianReal 0 1)

end

end Parisi.FiniteRecursion.Proofs
