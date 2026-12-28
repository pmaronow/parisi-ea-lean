module
public import Parisi.GibbsSpecification.Statements.Finite

namespace Parisi.GibbsSpecification.Proofs

private theorem mem_cylinder_congr {d : Dim} {A : Finset (Lattice d)} (s : Parisi.Spin A)
    (σ τ : Parisi.Spin (Lattice d)) (h : ∀ i ∈ A, σ i = τ i) :
    σ ∈ Parisi.cylinder A s ↔ τ ∈ Parisi.cylinder A s := by
  show (∀ i : A, σ i = s i) ↔ (∀ i : A, τ i = s i)
  constructor
  · intro hσ i
    rw [← h i.1 i.2]
    exact hσ i
  · intro hτ i
    rw [h i.1 i.2]
    exact hτ i

private theorem gsProbe_congr {d : Dim} {A B : Finset (Lattice d)}
    (s : Parisi.Spin A) (t : Parisi.Spin B) (σ τ : Parisi.Spin (Lattice d))
    (hA : ∀ i ∈ A, σ i = τ i) (hB : ∀ i ∈ B, σ i = τ i) :
    Parisi.gsProbe A s (Parisi.cylinder B t) σ =
      Parisi.gsProbe A s (Parisi.cylinder B t) τ := by
  have hA' : σ ∈ Parisi.cylinder A s ↔ τ ∈ Parisi.cylinder A s :=
    mem_cylinder_congr s σ τ hA
  have hB' : σ ∈ Parisi.cylinder B t ↔ τ ∈ Parisi.cylinder B t :=
    mem_cylinder_congr t σ τ hB
  have hI : σ ∈ Parisi.cylinder A s ∩ Parisi.cylinder B t ↔
      τ ∈ Parisi.cylinder A s ∩ Parisi.cylinder B t := by
    rw [Set.mem_inter_iff, Set.mem_inter_iff]
    exact and_congr hA' hB'
  unfold Parisi.gsProbe
  by_cases h : σ ∈ Parisi.cylinder A s ∩ Parisi.cylinder B t
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hI.mp h)]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (fun h' => h (hI.mpr h'))]

private theorem gsProbe_abs_le {d : Dim} {A B : Finset (Lattice d)}
    (s : Parisi.Spin A) (t : Parisi.Spin B) (σ : Parisi.Spin (Lattice d)) :
    |Parisi.gsProbe A s (Parisi.cylinder B t) σ| ≤ 1 := by
  unfold Parisi.gsProbe
  by_cases h : σ ∈ Parisi.cylinder A s ∩ Parisi.cylinder B t
  · rw [Set.indicator_of_mem h]
    simp
  · rw [Set.indicator_of_notMem h]
    simp

public theorem GSProbe : Parisi.GSProbeStatement := by
  unfold Parisi.GSProbeStatement
  intro d A B s t hAB
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold Parisi.gsExterior
    intro σ τ hagree
    exact mem_cylinder_congr t σ τ
      (fun i hi => hagree i (fun hiA => Finset.disjoint_left.mp hAB hiA hi))
  · intro σ τ hagree
    exact gsProbe_congr s t σ τ
      (fun i hi => hagree i (Finset.mem_union_left _ hi))
      (fun i hi => hagree i (Finset.mem_union_right _ hi))
  · intro σ
    exact gsProbe_abs_le s t σ

end Parisi.GibbsSpecification.Proofs

namespace Parisi

public theorem GSProbe : Parisi.GSProbeStatement :=
  Parisi.GibbsSpecification.Proofs.GSProbe

end Parisi
