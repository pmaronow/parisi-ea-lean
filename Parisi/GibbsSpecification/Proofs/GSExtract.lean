module
public import Parisi.GibbsSpecification.Statements.Lift

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory Filter Topology

private theorem torusSubseq_of_admissible {d : ℕ} {K : SpinGlass.Lattice d → ℝ}
    {Ks : ∀ n, SpinGlass.Torus d n → ℝ} {t γ : ℝ} (ht : 0 ≤ t)
    (hKs : SpinGlass.IsAdmissible K Ks) (j : ℕ → ℕ) (hj : StrictMono j) :
    ∃ (k : ℕ → ℕ) (Q : SpinGlass.JointLaw d), StrictMono k ∧
      SpinGlass.TorusSubsequenceConverges Ks t γ (j ∘ k) Q := by
  have hTight := SpinGlass.torusJointLaw_tight (γ := γ) ht hKs
  let laws : ℕ → SpinGlass.JointLaw d :=
    fun n => ⟨SpinGlass.torusJointLaw (Ks n) t γ, inferInstance⟩
  have hset : IsTightMeasureSet {((L : SpinGlass.JointLaw d) :
      Measure (SpinGlass.DisorderState d)) | L ∈ Set.range laws} := by
    convert hTight using 1
    ext μ
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨laws n, ⟨n, rfl⟩, rfl⟩
  have hcompact := isCompact_closure_of_isTightMeasureSet hset
  have hInst : PolishSpace (SpinGlass.State (SpinGlass.Lattice d)) := SpinGlass.state_polish d
  obtain ⟨L, -, k, hk, hconv⟩ :=
    hcompact.tendsto_subseq (x := fun m => laws (j m)) fun m => subset_closure ⟨j m, rfl⟩
  exact ⟨k, L, hk, hj.comp hk,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv⟩

public theorem GSExtract : Parisi.GSExtractStatement := by
  intro hA p d j hj
  have hK : SpinGlass.IsAdmissible (Parisi.gsK (Parisi.gsLatticeStep d)) (Parisi.gsKs d) :=
    (hA d).2.2
  exact torusSubseq_of_admissible (d := d.val) (t := p.t) (γ := p.γ) p.ht.le hK j hj

end Parisi.GibbsSpecification.Proofs
