module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi Spatial

variable {d : Dim} {L : Side}

private lemma tayG_nil_rep (hF : tayForms d L) (n R : ℕ) :
    tayRep n 0 R 1 (fun (_ : Config d L) (_ : Torus d L) => (1 : ℝ)) :=
  hF.1 n 0 0 n 0 R 1 1 _ (hF.2.1 n) (le_refl _) (by norm_num) (by omega) (le_refl _)

private lemma tayG_even_mul {r : Torus d L} {F G : Field d L}
    (hF : IsEven r F) (hG : IsEven r G) :
    IsEven r (fun σ x => F σ x * G σ x) := by
  intro σ x
  show F (flipped σ (x + x + r)) x * G (flipped σ (x + x + r)) x = F σ x * G σ x
  rw [hF σ x, hG σ x]

private lemma tayG_pair_even (hG : tayGFactors d L) (b s : Torus d L) (a : ℕ × ℕ)
    (n R : ℕ) (hs : s ≠ 0) (hb : radius b ≤ R) (hR : radius s ≤ 3 * R)
    (h1 : a.1 < n) (h2 : a.2 < n) :
    IsEven (b + b + s) (fun σ y => -1 * (tayGPhi b s a σ y * tayGV b s a σ y)) := by
  obtain ⟨⟨_, oP⟩, ⟨_, oV⟩⟩ := hG b s a n R hs hb hR h1 h2
  intro σ x
  show -1 * (tayGPhi b s a (flipped σ (x + x + (b + b + s))) x *
      tayGV b s a (flipped σ (x + x + (b + b + s))) x) =
    -1 * (tayGPhi b s a σ x * tayGV b s a σ x)
  rw [oP σ x, oV σ x]
  ring

private lemma tayG_pair_rep (hF : tayForms d L) (hG : tayGFactors d L)
    (b s : Torus d L) (a : ℕ × ℕ) (n R : ℕ) (hs : s ≠ 0) (hb : radius b ≤ R)
    (hR : radius s ≤ 3 * R) (h1 : a.1 < n) (h2 : a.2 < n) :
    tayRep n 2 (4 * R + 1) 4 (fun σ y => -1 * (tayGPhi b s a σ y * tayGV b s a σ y)) := by
  obtain ⟨⟨rP, _⟩, ⟨rV, _⟩⟩ := hG b s a n R hs hb hR h1 h2
  have hm := hF.2.2.2.2.1 n 1 1 (4 * R + 1) 2 2 _ _ rP rV
  have hs' := hF.2.2.2.2.2.1 n (1 + 1) (4 * R + 1) (2 * 2) (-1) _ hm
  exact hF.1 n (1 + 1) (4 * R + 1) n 2 (4 * R + 1) (|(-1 : ℝ)| * (2 * 2)) 4 _ hs'
    (le_refl _) (by norm_num) (le_refl _) (by norm_num)

private lemma tayG_words (hF : tayForms d L) (hG : tayGFactors d L)
    (b s : Torus d L) (n R : ℕ) (hs : s ≠ 0) (hb : radius b ≤ R)
    (hR : radius s ≤ 3 * R) (w : TayWord) (hw : tayGSlots n w) :
    tayRep n (2 * w.length) (4 * R + 1) (4 ^ w.length)
        (fun σ y => tayWord w (y + b) s σ) ∧
      IsEven (b + b + s) (fun σ y => tayWord w (y + b) s σ) := by
  induction w with
  | nil =>
    have hfun : (fun σ y => tayWord ([] : TayWord) (y + b) s σ) =
        fun (_ : Config d L) (_ : Torus d L) => (1 : ℝ) := by
      funext σ y
      simp [tayWord]
    refine ⟨?_, ?_⟩
    · rw [hfun, List.length_nil, mul_zero, pow_zero]
      exact tayG_nil_rep hF n (4 * R + 1)
    · rw [hfun]
      intro σ x
      rfl
  | cons a w ih =>
    have hw' : tayGSlots n w := fun z hz => hw z (by simp [hz])
    have ha : a.1 < n ∧ a.2 < n ∧ a.1 ≠ a.2 := hw a (by simp)
    obtain ⟨ihR, ihE⟩ := ih hw'
    have hpR := tayG_pair_rep hF hG b s a n R hs hb hR ha.1 ha.2.1
    have hpE := tayG_pair_even hG b s a n R hs hb hR ha.1 ha.2.1
    have hfield : (fun σ y => tayWord (a :: w) (y + b) s σ) =
        fun σ x => (fun σ y => -1 * (tayGPhi b s a σ y * tayGV b s a σ y)) σ x *
          (fun σ y => tayWord w (y + b) s σ) σ x := by
      funext σ y
      simp only [tayWord, List.map_cons, List.prod_cons, pairScore, tayGPhi, tayGV]
      ring
    have hmul := hF.2.2.2.2.1 n 2 (2 * w.length) (4 * R + 1) 4 (4 ^ w.length) _ _ hpR ihR
    refine ⟨?_, ?_⟩
    · rw [hfield]
      have hfin := hF.1 n (2 + 2 * w.length) (4 * R + 1) n (2 * (a :: w).length) (4 * R + 1)
        (4 * 4 ^ w.length) (4 ^ (a :: w).length) _ hmul (le_refl _)
        (by simp only [List.length_cons]; omega) (le_refl _)
        (by rw [List.length_cons, pow_succ]; linarith)
      exact hfin
    · rw [hfield]
      exact tayG_even_mul hpE ihE

public theorem TayGProducts : Parisi.TayGProductsStatement := by
  intro d L hF hG b s w n R hs hb hR hw
  exact tayG_words hF hG b s n R hs hb hR w hw

end Parisi.TaylorExpansion.Proofs
