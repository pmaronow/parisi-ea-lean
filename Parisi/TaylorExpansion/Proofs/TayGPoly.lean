module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Spatial Contracts

variable {d : Dim} {L : Side}

private lemma rep_mono {n v R n' v' R' : ℕ} {c c' : ℝ} {f : Field d L}
    (hf : tayForms d L) (h : tayRep n v R c f) (hn : n ≤ n') (hv : v ≤ v')
    (hR : R ≤ R') (hc : c ≤ c') : tayRep n' v' R' c' f := by
  unfold tayForms at hf
  exact hf.1 _ _ _ _ _ _ _ _ _ h hn hv hR hc

private lemma rep_zero_form (hf : tayForms d L) (n : ℕ) :
    tayRep n 0 0 0 (fun (_ : Config d L) (_ : Torus d L) => (0 : ℝ)) := by
  unfold tayForms at hf
  exact hf.2.2.1 n

private lemma rep_smul {n v R : ℕ} {c a : ℝ} {f : Field d L} (hf : tayForms d L)
    (h : tayRep n v R c f) :
    tayRep n v R (|a| * c) (fun σ x => a * f σ x) := by
  unfold tayForms at hf
  exact hf.2.2.2.2.2.1 _ _ _ _ _ _ h

private lemma rep_add {n v R : ℕ} {c e : ℝ} {f g : Field d L} (hf : tayForms d L)
    (h1 : tayRep n v R c f) (h2 : tayRep n v R e g) :
    tayRep n v R (c + e) (fun σ x => f σ x + g σ x) := by
  unfold tayForms at hf
  exact hf.2.2.2.1 _ _ _ _ _ _ _ h1 h2

private lemma mass_cons_word (c : ℝ) (w : TayWord) (tl : TayWords) :
    Spatial.mass ((c, w) :: tl) = |c| + Spatial.mass tl := by
  simp [Spatial.mass]

private lemma tayPoly_cons_word (c : ℝ) (w : TayWord) (tl : TayWords)
    (b s : Torus d L) :
    (fun (σ : Config d L) (y : Torus d L) => tayPoly ((c, w) :: tl) (y + b) s σ) =
      fun σ y => c * tayWord w (y + b) s σ + tayPoly tl (y + b) s σ := by
  funext σ y
  simp [tayPoly, evalList]

private lemma tayPoly_nil_field (b s : Torus d L) :
    (fun (σ : Config d L) (y : Torus d L) => tayPoly ([] : TayWords) (y + b) s σ) =
      fun (_ : Config d L) (_ : Torus d L) => (0 : ℝ) := by
  funext σ y
  simp [tayPoly, evalList]

private lemma tayGPoly_rep (hf : tayForms d L) (hp : tayGProducts d L)
    (b s : Torus d L) (n m R : ℕ) (hs : s ≠ 0) (hb : radius b ≤ R)
    (hR : radius s ≤ 3 * R) (W : TayWords) :
    (∀ a ∈ W, a.2.length < 2 * m ∧ tayGSlots (n + 4 * m) a.2) →
      tayRep (n + 4 * m) (4 * m) (4 * R + 1) (tayGScale m * Spatial.mass W)
        (fun σ y => tayPoly W (y + b) s σ) := by
  unfold tayGProducts at hp
  induction W with
  | nil =>
    intro _
    have h1 : tayRep (n + 4 * m) (4 * m) (4 * R + 1) 0
        (fun (_ : Config d L) (_ : Torus d L) => (0 : ℝ)) :=
      rep_mono hf (rep_zero_form hf (n + 4 * m)) (le_refl _) (Nat.zero_le _)
        (Nat.zero_le _) (le_refl _)
    have hc : tayGScale m * Spatial.mass ([] : TayWords) = 0 := by
      simp [Spatial.mass]
    rw [hc, tayPoly_nil_field]
    exact h1
  | cons hd tl ih =>
    intro hW
    obtain ⟨c, w⟩ := hd
    have hlen : w.length < 2 * m := (hW (c, w) (by simp)).1
    have hslots : tayGSlots (n + 4 * m) w := (hW (c, w) (by simp)).2
    have htl : ∀ a ∈ tl, a.2.length < 2 * m ∧ tayGSlots (n + 4 * m) a.2 :=
      fun a ha => hW a (by simp [ha])
    have hprod := (hp b s w (n + 4 * m) R hs hb hR hslots)
    obtain ⟨hprod, -⟩ := hprod
    have hw1 : tayRep (n + 4 * m) (4 * m) (4 * R + 1) ((4 : ℝ) ^ w.length)
        (fun σ y => tayWord w (y + b) s σ) :=
      rep_mono hf hprod (le_refl _) (by omega) (le_refl _) (le_refl _)
    have hhead : tayRep (n + 4 * m) (4 * m) (4 * R + 1) (|c| * (4 : ℝ) ^ w.length)
        (fun σ y => c * tayWord w (y + b) s σ) :=
      rep_smul (a := c) hf hw1
    have hsum := rep_add hf hhead (ih htl)
    have hle : (4 : ℝ) ^ w.length ≤ tayGScale m := by
      unfold tayGScale
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hbound : |c| * (4 : ℝ) ^ w.length + tayGScale m * Spatial.mass tl ≤
        tayGScale m * (|c| + Spatial.mass tl) := by
      nlinarith [mul_le_mul_of_nonneg_left hle (abs_nonneg c)]
    rw [mass_cons_word, tayPoly_cons_word]
    exact rep_mono hf hsum (le_refl _) (le_refl _) (le_refl _) hbound

public theorem TayGPoly : Parisi.TayGPolyStatement := by
  unfold Parisi.TayGPolyStatement
  intro d L hf hp b s n m R hs hb hR W hW
  exact tayGPoly_rep hf hp b s n m R hs hb hR W hW

end Parisi.TaylorExpansion.Proofs
