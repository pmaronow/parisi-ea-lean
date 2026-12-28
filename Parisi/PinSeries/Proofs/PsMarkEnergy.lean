module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

private lemma amp_zero_or_one (d : Parisi.Dim) (L : Parisi.Side) (i : Parisi.Spatial.System)
    (x : Parisi.Torus d L) :
    Parisi.Spatial.amp d L i ∅ x = 0 ∨ Parisi.Spatial.amp d L i ∅ x = 1 := by
  simp only [Parisi.Spatial.amp]
  split_ifs <;> simp

private lemma sign_pm (s : Bool) : Parisi.sign s = 1 ∨ Parisi.sign s = -1 := by
  unfold Parisi.sign
  split_ifs <;> simp

private lemma sq_sqrt_sign_le (v s x : ℝ) (hv : v = 0 ∨ v = 1) (hs : s = 1 ∨ s = -1)
    (hx : 0 ≤ x) : (v * Real.sqrt x * s) ^ 2 ≤ x := by
  rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [Real.sq_sqrt hx, hx]

private lemma markRow_sq_le (i : Parisi.Spatial.System) (d : Parisi.Dim) (L : Parisi.Side)
    (r : ℕ) (hδ : 0 ≤ Parisi.Spatial.delta d)
    (h : Parisi.PsSpin d L × Parisi.PsLeaf d r) (a : Parisi.PsIndex d L r) :
    Parisi.psMarkRow i h a ^ 2 ≤
      (if a.2.1.val = Parisi.Cascade.child h.2.val a.1 then Parisi.Spatial.delta d else 0) := by
  unfold Parisi.psMarkRow
  split_ifs with hc
  · exact sq_sqrt_sign_le _ _ _ (amp_zero_or_one d L i _) (sign_pm _) hδ
  · simp

private lemma level_site_le (i : Parisi.Spatial.System) (d : Parisi.Dim) (L : Parisi.Side)
    (r : ℕ) (hδ : 0 ≤ Parisi.Spatial.delta d)
    (h : Parisi.PsSpin d L × Parisi.PsLeaf d r)
    (j : Fin (Parisi.Spatial.depth d)) (x : Parisi.Torus d L) :
    (∑ p : ↥(Parisi.psPrefixes d r j), Parisi.psMarkRow i h ⟨j, (p, x)⟩ ^ 2) ≤
      Parisi.Spatial.delta d := by
  calc (∑ p : ↥(Parisi.psPrefixes d r j), Parisi.psMarkRow i h ⟨j, (p, x)⟩ ^ 2)
      ≤ ∑ p : ↥(Parisi.psPrefixes d r j),
          (if (p : Parisi.Cascade.Branches (j.val + 1)) = Parisi.Cascade.child h.2.val j then
            Parisi.Spatial.delta d else 0) :=
        Finset.sum_le_sum fun p _ => markRow_sq_le i d L r hδ h ⟨j, (p, x)⟩
    _ = ∑ c ∈ Parisi.psPrefixes d r j,
          (if c = Parisi.Cascade.child h.2.val j then Parisi.Spatial.delta d else 0) :=
        Finset.sum_coe_sort (Parisi.psPrefixes d r j)
          (fun c => if c = Parisi.Cascade.child h.2.val j then Parisi.Spatial.delta d else 0)
    _ = (if Parisi.Cascade.child h.2.val j ∈ Parisi.psPrefixes d r j then
          Parisi.Spatial.delta d else 0) :=
        Finset.sum_ite_eq' _ _ (fun _ => Parisi.Spatial.delta d)
    _ ≤ Parisi.Spatial.delta d := by
        split_ifs
        · exact le_refl _
        · exact hδ

private lemma kappa_le_one (d : Parisi.Dim) : Parisi.Spatial.kappa d ≤ 1 := by
  unfold Parisi.Spatial.kappa
  rw [Real.exp_le_one_iff]
  have h0 : 1 ≤ d.val := PNat.pos d
  have h1 : (1 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast h0
  have hl : 0 ≤ Real.log (d.val : ℝ) := Real.log_nonneg h1
  have h5 : 0 ≤ Real.log (d.val : ℝ) ^ 5 := pow_nonneg hl 5
  linarith

private lemma sum_site_ite (d : Parisi.Dim) (L : Parisi.Side) (B : Finset (Parisi.Torus d L))
    (c : ℝ) : (∑ x : Parisi.Torus d L, (if x ∈ B then c else 0)) = (B.card : ℝ) * c := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

public theorem PsMarkEnergy : Parisi.PsMarkEnergyStatement := by
  intro haux p d L r i B h
  have hA := haux p d L
  unfold Parisi.Spatial.auxFacts at hA
  obtain ⟨-, hδpos, -, hdk, -⟩ := hA
  have hδ : 0 ≤ Parisi.Spatial.delta d := hδpos.le
  have hκ : Parisi.Spatial.kappa d ≤ 1 := kappa_le_one d
  have hdepth : (Parisi.Spatial.depth d : ℝ) * Parisi.Spatial.delta d ≤ 1 := by linarith
  have hB : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type_right]
  calc _ ≤ ∑ j : Fin (Parisi.Spatial.depth d), ∑ x : Parisi.Torus d L,
          (if x ∈ B then Parisi.Spatial.delta d else 0) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x ∈ B
        · simp only [hx, ↓reduceIte]
          exact level_site_le i d L r hδ h j x
        · simp [hx]
    _ = (Parisi.Spatial.depth d : ℝ) * ((B.card : ℝ) * Parisi.Spatial.delta d) := by
        simp only [sum_site_ite, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ = (B.card : ℝ) * ((Parisi.Spatial.depth d : ℝ) * Parisi.Spatial.delta d) := by ring
    _ ≤ (B.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hdepth hB
    _ = (B.card : ℝ) := mul_one _

end Parisi.PinSeries.Proofs
