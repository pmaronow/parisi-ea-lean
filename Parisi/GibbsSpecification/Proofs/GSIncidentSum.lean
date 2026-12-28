module
public import Parisi.GibbsSpecification.Statements.Energy

namespace Parisi.GibbsSpecification.Proofs

open Parisi Contracts

private theorem gsBond_inj {d : Dim} {V : Type} [AddCommGroup V] {e : Axis d → V}
    {h : gsDirections e} {x y : V} {i j : Axis d}
    (hxy : gsBond e h x i = gsBond e h y j) : x = y ∧ i = j := by
  have h1 : gsPair e (x, i) = gsPair e (y, j) := congrArg Subtype.val hxy
  exact Prod.mk.inj (h.2.2 h1)

public theorem GSIncidentSum : Parisi.GSIncidentSumStatement := by
  unfold Parisi.GSIncidentSumStatement
  intro d V _ _ e h A f hf
  unfold Parisi.gsInteraction
  obtain ⟨S, hS⟩ : ∃ S : Finset (V × Axis d), S = A ×ˢ (Finset.univ : Finset (Axis d)) :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (V × Axis d), T = S.filter (fun a => a.1 - e a.2 ∉ A) :=
    ⟨_, rfl⟩
  have memS : ∀ a : V × Axis d, a ∈ S ↔ a.1 ∈ A := by
    intro a
    rw [hS, Finset.mem_product]
    simp
  have memT : ∀ a : V × Axis d, a ∈ T ↔ a.1 ∈ A ∧ a.1 - e a.2 ∉ A := by
    intro a
    rw [hT, Finset.mem_filter, memS]
  have injS : Set.InjOn (fun a : V × Axis d => gsBond e h a.1 a.2) ↑S := by
    intro a _ b _ hab
    exact Prod.ext (gsBond_inj hab).1 (gsBond_inj hab).2
  have injT : Set.InjOn (fun a : V × Axis d => gsBond e h (a.1 - e a.2) a.2) ↑T := by
    intro a _ b _ hab
    obtain ⟨h1, h2⟩ := gsBond_inj hab
    rw [← h2] at h1
    exact Prod.ext (sub_left_inj.mp h1) h2
  have hdisj : Disjoint (S.image (fun a : V × Axis d => gsBond e h a.1 a.2))
      (T.image (fun a : V × Axis d => gsBond e h (a.1 - e a.2) a.2)) := by
    rw [Finset.disjoint_left]
    intro b hbP hbQ
    obtain ⟨⟨x, i⟩, hx, hxb⟩ := Finset.mem_image.mp hbP
    obtain ⟨⟨y, j⟩, hy, hyb⟩ := Finset.mem_image.mp hbQ
    have hxA : x ∈ A := (memS (x, i)).mp hx
    have hyA : y - e j ∉ A := ((memT (y, j)).mp hy).2
    have hxb' : gsBond e h x i = b := hxb
    have hyb' : gsBond e h (y - e j) j = b := hyb
    obtain ⟨h1, _⟩ := gsBond_inj (hyb'.trans hxb'.symm)
    exact hyA (by rw [h1]; exact hxA)
  refine (tsum_eq_sum (s := S.image (fun a : V × Axis d => gsBond e h a.1 a.2) ∪
      T.image (fun a : V × Axis d => gsBond e h (a.1 - e a.2) a.2)) ?_).trans ?_
  ·
    intro b hb
    try dsimp only
    by_cases hex : ∃ x ∈ A, x ∈ b.val
    · simp only [hex, ↓reduceIte]
      by_cases hr : b.val ∈ Set.range (gsPair e)
      · exfalso
        obtain ⟨⟨y, j⟩, hyj⟩ := hr
        obtain ⟨x, hxA, hxb⟩ := hex
        rw [← hyj] at hxb
        have hxb2 : x ∈ Sym2.mk y (y + e j) := hxb
        have hyj' : gsBond e h y j = b := Subtype.ext hyj
        rcases Sym2.mem_iff.mp hxb2 with h1 | h1
        · have hyA : y ∈ A := by rw [← h1]; exact hxA
          exact hb (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(y, j), (memS (y, j)).mpr hyA, hyj'⟩))
        · by_cases hyA : y ∈ A
          · exact hb (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(y, j), (memS (y, j)).mpr hyA, hyj'⟩))
          · have hxA' : y + e j ∈ A := by rw [← h1]; exact hxA
            have hnot : y + e j - e j ∉ A := by rw [add_sub_cancel_right]; exact hyA
            have hmemT : (y + e j, j) ∈ T := (memT (y + e j, j)).mpr ⟨hxA', hnot⟩
            have hbQ : gsBond e h (y + e j - e j) j = b :=
              Subtype.ext (by show gsPair e (y + e j - e j, j) = b.val
                              rw [add_sub_cancel_right]; exact hyj)
            exact hb (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(y + e j, j), hmemT, hbQ⟩))
      · exact hf b hr
    · simp only [hex, ↓reduceIte]
  · have hSF : ∑ a ∈ S, f (gsBond e h a.1 a.2) = ∑ x ∈ A, ∑ i, f (gsBond e h x i) := by
      rw [hS]
      exact Finset.sum_product _ _ _
    have hTH : ∑ a ∈ T, f (gsBond e h (a.1 - e a.2) a.2) =
        ∑ x ∈ A, ∑ i, (if x - e i ∈ A then 0 else f (gsBond e h (x - e i) i)) := by
      rw [hT, Finset.sum_filter, hS, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro i _
      by_cases hm : x - e i ∈ A <;> simp [hm]
    have hR : ∑ x ∈ A, ∑ i, (f (gsBond e h x i) +
        (if x - e i ∈ A then 0 else f (gsBond e h (x - e i) i))) =
        ∑ a ∈ S, f (gsBond e h a.1 a.2) + ∑ a ∈ T, f (gsBond e h (a.1 - e a.2) a.2) := by
      rw [hSF, hTH]
      simp only [Finset.sum_add_distrib]
    rw [Finset.sum_union hdisj, Finset.sum_image injS, Finset.sum_image injT, hR]
    congr 1
    · apply Finset.sum_congr rfl
      intro a ha
      have hc : ∃ x ∈ A, x ∈ (gsBond e h a.1 a.2).val :=
        ⟨a.1, (memS a).mp ha, Sym2.mem_mk_left _ _⟩
      simp only [hc, ↓reduceIte]
    · apply Finset.sum_congr rfl
      intro a ha
      have haA : a.1 ∈ A := ((memT a).mp ha).1
      have hmem : a.1 ∈ Sym2.mk (a.1 - e a.2) (a.1 - e a.2 + e a.2) := by
        rw [sub_add_cancel]
        exact Sym2.mem_mk_right _ _
      have hc : ∃ x ∈ A, x ∈ (gsBond e h (a.1 - e a.2) a.2).val := ⟨a.1, haA, hmem⟩
      simp only [hc, ↓reduceIte]

end Parisi.GibbsSpecification.Proofs
