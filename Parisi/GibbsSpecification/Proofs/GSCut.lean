module
public import Parisi.GibbsSpecification.Statements.Range

namespace Parisi.GibbsSpecification.Proofs

open Set

private theorem bondValue_pad_pair {V : Type} [AddCommGroup V] (p : Parameters) (d : Dim)
    (e : Axis d → V) (hinj : Function.Injective (gsPair e)) (ω : Disorder d V)
    (a : V × Axis d) (hnd : ¬(gsPair e a).IsDiag) :
    SpinGlass.bondValue (gsPad p e ω) (gsPair e a) = coupling p d * ω a.1 (some a.2) := by
  simp only [SpinGlass.bondValue, hnd, not_false_eq_true, ↓reduceDIte, gsPad, Sum.elim_inl]
  exact hinj.extend_apply _ _ a

private theorem mem_pair_of_residue (hRefl : Parisi.GSReflectStatement)
    (hShort : Parisi.GSShortStatement) (hDisp : Parisi.GSDisplacementStatement)
    (d : Dim) (n : ℕ) (hn : 0 < n) (u v : Lattice d)
    (hR : SpinGlass.latticeRadius (v - u) ≤ 1)
    (hres : SpinGlass.residue n (v - u) ∈ range (gsSigned (gsTorusStep d n))) :
    Sym2.mk u v ∈ range (gsPair (gsLatticeStep d)) :=
  (hDisp d (Lattice d) (gsLatticeStep d) u v).2 ((hRefl hShort d n hn (v - u) hR).1 hres)

private theorem cut_inl (hDir : Parisi.GSDirectionsStatement)
    (hShort : Parisi.GSShortStatement) (hRefl : Parisi.GSReflectStatement)
    (hDisp : Parisi.GSDisplacementStatement) (hReduce : Parisi.GSReducePairStatement)
    (p : Parameters) (d : Dim) (n : ℕ) (hn : 0 < n)
    (ω : Disorder d (SpinGlass.Torus d.val n)) (b : SpinGlass.Bond (Lattice d)) :
    SpinGlass.cutoffDisorder SpinGlass.latticeRadius 1
        (SpinGlass.repeatDisorder (gsPad p (gsTorusStep d n) ω)) (Sum.inl b) =
      gsPad p (gsLatticeStep d) (ω ∘ SpinGlass.residue n) (Sum.inl b) := by
  have hLd : gsDirections (gsLatticeStep d) := (hDir d).1
  obtain ⟨-, -, hLinj⟩ := hLd
  obtain ⟨-, hTne', hTinj⟩ := (hDir d).2 n hn
  have hTne : ∀ i : Axis d, gsTorusStep d n i ≠ 0 := hTne'
  have hLen : ∀ i : Axis d, SpinGlass.latticeRadius (gsLatticeStep d i) ≤ 1 := by
    intro i
    have h := (hShort d (i, true)).1
    simpa [gsSigned] using h
  have hLHS : SpinGlass.cutoffDisorder SpinGlass.latticeRadius 1
        (SpinGlass.repeatDisorder (gsPad p (gsTorusStep d n) ω)) (Sum.inl b) =
      if SpinGlass.bondRadius SpinGlass.latticeRadius b ≤ 1 then
        SpinGlass.bondValue (gsPad p (gsTorusStep d n) ω) (Sym2.map (SpinGlass.residue n) b.val)
      else 0 := rfl
  by_cases hin : ∃ a : Lattice d × Axis d, gsPair (gsLatticeStep d) a = b.val
  ·
    obtain ⟨⟨y, i⟩, hy⟩ := hin
    have hb : b.val = Sym2.mk y (y + gsLatticeStep d i) := hy.symm
    have hBlen : SpinGlass.bondRadius SpinGlass.latticeRadius b ≤ 1 := by
      rw [SpinGlass.bondRadius_eq SpinGlass.latticeRadius SpinGlass.latticeRadius_neg hb]
      have hdiff : y + gsLatticeStep d i - y = gsLatticeStep d i := by abel
      rw [hdiff]
      exact hLen i
    have hRHS : gsPad p (gsLatticeStep d) (ω ∘ SpinGlass.residue n) (Sum.inl b) =
        coupling p d * ω (SpinGlass.residue n y) (some i) := by
      simp only [gsPad, Sum.elim_inl]
      rw [← hy]
      exact hLinj.extend_apply _ _ (y, i)
    have hnd : ¬(gsPair (gsTorusStep d n) (SpinGlass.residue n y, i)).IsDiag := by
      intro h
      have h' : SpinGlass.residue n y = SpinGlass.residue n y + gsTorusStep d n i :=
        Sym2.mk_isDiag_iff.mp h
      exact hTne i (by simpa using h'.symm)
    rw [hLHS, hRHS, ← hy, (hReduce d n y y).2 i]
    simp only [hBlen, ↓reduceIte]
    exact bondValue_pad_pair p d (gsTorusStep d n) hTinj ω (SpinGlass.residue n y, i) hnd
  ·
    have hRHS0 : gsPad p (gsLatticeStep d) (ω ∘ SpinGlass.residue n) (Sum.inl b) = 0 := by
      simp only [gsPad, Sum.elim_inl]
      exact Function.extend_apply' _ _ _ hin
    rw [hLHS, hRHS0]
    by_cases hBlen : SpinGlass.bondRadius SpinGlass.latticeRadius b ≤ 1
    · simp only [hBlen, ↓reduceIte]
      obtain ⟨x, z, hxz⟩ : ∃ x z : Lattice d, b.val = Sym2.mk x z :=
        ⟨(Quot.out b.val).1, (Quot.out b.val).2, (Quot.out_eq b.val).symm⟩
      have hR : SpinGlass.latticeRadius (z - x) ≤ 1 := by
        rw [← SpinGlass.bondRadius_eq SpinGlass.latticeRadius SpinGlass.latticeRadius_neg hxz]
        exact hBlen
      by_cases hd : (Sym2.map (SpinGlass.residue n) b.val).IsDiag
      ·
        simp [SpinGlass.bondValue, hd]
      ·
        have hnot : ¬∃ a : SpinGlass.Torus d.val n × Axis d,
            gsPair (gsTorusStep d n) a = Sym2.map (SpinGlass.residue n) b.val := by
          rintro ⟨⟨y, i⟩, hy⟩
          rw [hxz, Sym2.map_mk] at hy
          have hy2 : Sym2.mk y (y + gsTorusStep d n i) =
              Sym2.mk (SpinGlass.residue n x) (SpinGlass.residue n z) := hy
          rcases Sym2.eq_iff.mp hy2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          ·
            have hres : SpinGlass.residue n (z - x) = gsSigned (gsTorusStep d n) (i, true) := by
              rw [(hReduce d n x z).1]
              show SpinGlass.residue n z - SpinGlass.residue n x = gsTorusStep d n i
              rw [← h2, ← h1]
              abel
            have hmem := mem_pair_of_residue hRefl hShort hDisp d n hn x z hR
              ⟨(i, true), hres.symm⟩
            obtain ⟨a, ha⟩ := hmem
            exact hin ⟨a, ha.trans hxz.symm⟩
          ·
            have hres : SpinGlass.residue n (x - z) = gsSigned (gsTorusStep d n) (i, true) := by
              rw [(hReduce d n z x).1]
              show SpinGlass.residue n x - SpinGlass.residue n z = gsTorusStep d n i
              rw [← h2, ← h1]
              abel
            have hR' : SpinGlass.latticeRadius (x - z) ≤ 1 := by
              rw [← neg_sub, SpinGlass.latticeRadius_neg]
              exact hR
            have hmem := mem_pair_of_residue hRefl hShort hDisp d n hn z x hR'
              ⟨(i, true), hres.symm⟩
            rw [Sym2.eq_swap] at hmem
            obtain ⟨a, ha⟩ := hmem
            exact hin ⟨a, ha.trans hxz.symm⟩
        simp only [SpinGlass.bondValue, hd, not_false_eq_true, ↓reduceDIte, gsPad, Sum.elim_inl]
        exact Function.extend_apply' _ _ _ hnot
    · simp only [hBlen, ↓reduceIte]

public theorem GSCut : Parisi.GSCutStatement := by
  unfold Parisi.GSCutStatement
  intro hDir hShort hRefl hDisp hReduce p d n hn ω
  funext s
  rcases s with b | x
  · exact cut_inl hDir hShort hRefl hDisp hReduce p d n hn ω b
  · rfl

end Parisi.GibbsSpecification.Proofs
