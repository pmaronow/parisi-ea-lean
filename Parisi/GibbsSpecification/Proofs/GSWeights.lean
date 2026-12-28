module
public import Parisi.GibbsSpecification.Statements.Continuity

@[expose] public section
noncomputable section
open Set
namespace Parisi.GibbsSpecification.Proofs

open Parisi

private lemma fill_continuous {d : Dim} (A : Finset (Lattice d)) (u : Spin A) :
    Continuous (fun σ : Spin (Lattice d) =>
      fun x : Lattice d => if h : x ∈ A then u ⟨x, h⟩ else σ x) := by
  refine continuous_pi fun x => ?_
  by_cases h : x ∈ A
  · simp only [h, ↓reduceDIte]
    exact continuous_const
  · simp only [h, ↓reduceDIte]
    exact continuous_apply x

private lemma exp_fill_continuous {d : Dim} (p : Parameters) (A : Finset (Lattice d))
    (hE : GSEnergyContinuousStatement) (u : Spin A) :
    Continuous (fun q : Disorder d (Lattice d) × Spin (Lattice d) =>
      Real.exp (localEnergy p q.1 A (fun x => if h : x ∈ A then u ⟨x, h⟩ else q.2 x))) := by
  have hL : Continuous (fun q : Disorder d (Lattice d) × Spin (Lattice d) =>
      localEnergy p q.1 A (fun x => if h : x ∈ A then u ⟨x, h⟩ else q.2 x)) :=
    (hE p d A).comp (continuous_fst.prodMk ((fill_continuous A u).comp continuous_snd))
  exact Real.continuous_exp.comp hL

private lemma sum_pos_of_mem {ι : Type} [Fintype ι] (s : ι) (w : ι → ℝ)
    (hw : ∀ u, 0 < w u) : 0 < ∑ u, w u :=
  Finset.sum_pos (fun u _ => hw u) ⟨s, Finset.mem_univ s⟩

private lemma ratio_mem_Icc {ι : Type} [Fintype ι] (s : ι) (w : ι → ℝ)
    (hw : ∀ u, 0 < w u) : w s / ∑ u, w u ∈ Icc (0 : ℝ) 1 :=
  have hpos := sum_pos_of_mem s w hw
  ⟨div_nonneg (hw s).le hpos.le,
    (div_le_one hpos).mpr (Finset.single_le_sum (fun u _ => (hw u).le) (Finset.mem_univ s))⟩

public theorem GSWeights : Parisi.GSWeightsStatement := by
  intro hE p d A s
  refine ⟨?_, ?_⟩
  · show Continuous (fun q : Disorder d (Lattice d) × Spin (Lattice d) =>
      Real.exp (localEnergy p q.1 A (fun x => if h : x ∈ A then s ⟨x, h⟩ else q.2 x)) /
        ∑ u : Spin A, Real.exp (localEnergy p q.1 A (fun x => if h : x ∈ A then u ⟨x, h⟩ else q.2 x)))
    refine (exp_fill_continuous p A hE s).div
      (continuous_finsetSum _ fun u _ => exp_fill_continuous p A hE u) ?_
    intro q
    exact (sum_pos_of_mem s _ fun u => Real.exp_pos _).ne'
  · intro ω σ
    exact ratio_mem_Icc (w := fun u : Spin A =>
      Real.exp (localEnergy p ω A (fun x => if h : x ∈ A then u ⟨x, h⟩ else σ x))) s
      (fun u => Real.exp_pos _)

end Parisi.GibbsSpecification.Proofs
