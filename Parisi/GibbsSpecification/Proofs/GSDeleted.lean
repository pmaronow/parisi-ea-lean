module
public import Parisi.GibbsSpecification.Statements.Range

namespace Parisi.GibbsSpecification.Proofs

private theorem bondRadius_le_one_of_mem_range
    (hS : Parisi.GSShortStatement) (d : Parisi.Dim) (n : ℕ) (hn : 0 < n)
    (e : SpinGlass.Bond (SpinGlass.Torus d.val n))
    (he : e.val ∈ Set.range (Parisi.gsPair (Parisi.gsTorusStep d n))) :
    SpinGlass.bondRadius SpinGlass.residueSize e ≤ 1 := by
  obtain ⟨a, ha⟩ := he
  have hbond : e.val = Sym2.mk a.1 (a.1 + Parisi.gsTorusStep d n a.2) := ha.symm
  have hdiff : a.1 + Parisi.gsTorusStep d n a.2 - a.1 =
      Parisi.gsSigned (Parisi.gsTorusStep d n) (a.2, true) := by
    simp [Parisi.gsSigned]
  rw [SpinGlass.bondRadius_eq SpinGlass.residueSize SpinGlass.residueSize_neg hbond, hdiff]
  exact ((hS d (a.2, true)).2 n hn).2

private theorem gsPad_inl_eq_zero_of_not_mem_range (p : Parisi.Parameters) (d : Parisi.Dim)
    (n : ℕ) (ω : Parisi.Disorder d (SpinGlass.Torus d.val n))
    (e : SpinGlass.Bond (SpinGlass.Torus d.val n))
    (hmem : e.val ∉ Set.range (Parisi.gsPair (Parisi.gsTorusStep d n))) :
    Parisi.gsPad p (Parisi.gsTorusStep d n) ω (Sum.inl e) = 0 := by
  unfold Parisi.gsPad
  rw [Sum.elim_inl]
  exact Function.extend_apply' _ _ _ (fun h => hmem (Set.mem_range.mpr h))

private theorem deleted_term_eq_zero
    (hS : Parisi.GSShortStatement) (p : Parisi.Parameters) (d : Parisi.Dim) (n : ℕ)
    (hn : 0 < n) (ω : Parisi.Disorder d (SpinGlass.Torus d.val n))
    (S : Finset (SpinGlass.Torus d.val n)) (e : SpinGlass.Bond (SpinGlass.Torus d.val n)) :
    (if (∃ x ∈ S, x ∈ e.val) ∧ 1 < SpinGlass.bondRadius SpinGlass.residueSize e then
        |Parisi.gsPad p (Parisi.gsTorusStep d n) ω (Sum.inl e)| else 0) = 0 := by
  split_ifs with hcond
  · by_cases hmem : e.val ∈ Set.range (Parisi.gsPair (Parisi.gsTorusStep d n))
    · exact absurd (bondRadius_le_one_of_mem_range hS d n hn e hmem) (not_le.mpr hcond.2)
    · rw [gsPad_inl_eq_zero_of_not_mem_range p d n ω e hmem, abs_zero]
  · rfl

public theorem GSDeleted : Parisi.GSDeletedStatement := by
  unfold Parisi.GSDeletedStatement
  intro hS p d n hn ω S
  unfold SpinGlass.torusDeletedBondMass
  exact Finset.sum_eq_zero (fun e _ => deleted_term_eq_zero hS p d n hn ω S e)

end Parisi.GibbsSpecification.Proofs
