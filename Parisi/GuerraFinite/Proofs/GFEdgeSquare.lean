module
public import Parisi.GuerraFinite.Statements.Covariance

namespace Parisi.GuerraFinite.Proofs

open Finset

private lemma gfes_sign_sq (b : Bool) : Parisi.sign b * Parisi.sign b = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma gfes_sq_sum {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ)
    (hf : ∀ i, f i * f i = 1) :
    (∑ i, f i) ^ 2 - (Fintype.card V : ℝ) =
      ∑ i, ∑ j, (if i = j then 0 else f i * f j) := by
  have h1 : ∀ i j, f i * f j =
      (if i = j then 1 else 0) + (if i = j then 0 else f i * f j) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp [hf]
    · simp [h]
  have h2 : ∑ i, ∑ j, f i * f j =
      ∑ i, ∑ j, ((if i = j then 1 else 0) + (if i = j then 0 else f i * f j)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [h2]
  simp [Finset.sum_add_distrib]

private noncomputable def gfes_symF {V : Type} (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => f i * f j, fun _ _ => mul_comm _ _⟩

private lemma gfes_symF_mk {V : Type} (f : V → ℝ) (a b : V) :
    gfes_symF f s(a, b) = f a * f b := rfl

private lemma gfes_edgeSign_mul {V : Type} (σ τ : Parisi.Spin V) (e : Parisi.Edge V) :
    Parisi.edgeSign σ e * Parisi.edgeSign τ e =
      gfes_symF (fun i => Parisi.sign (σ i) * Parisi.sign (τ i)) e.val := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    simp only [Parisi.edgeSign, gfes_symF_mk, Sym2.lift_mk]
    ring

private lemma gfes_fiber {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ) (e : Sym2 V) :
    ∑ p ∈ univ.filter (fun p : V × V => s(p.1, p.2) = e),
        (if p.1 = p.2 then 0 else f p.1 * f p.2) =
      if ¬ e.IsDiag then 2 * gfes_symF f e else 0 := by
  induction e using Sym2.ind with
  | h a b =>
    by_cases hab : a = b
    · have hdiag : (s(a, b) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.mpr hab
      simp only [hdiag, not_true_eq_false, ↓reduceIte]
      apply Finset.sum_eq_zero
      rintro ⟨x, y⟩ hp
      have hxy : s(x, y) = s(a, b) := (Finset.mem_filter.mp hp).2
      rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hab]
    · have hnd : ¬ (s(a, b) : Sym2 V).IsDiag := fun h => hab (Sym2.mk_isDiag_iff.mp h)
      have hne : ((a, b) : V × V) ≠ (b, a) := fun h => hab (congrArg Prod.fst h)
      have hfib : univ.filter (fun p : V × V => s(p.1, p.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp
      simp only [hnd, not_false_eq_true, ↓reduceIte]
      rw [hfib, Finset.sum_pair hne, gfes_symF_mk]
      simp [hab, Ne.symm hab]
      ring

private lemma gfes_sum_edge {V : Type} [Fintype V] [DecidableEq V] (g : Sym2 V → ℝ) :
    ∑ e : Sym2 V, (if ¬ e.IsDiag then g e else 0) = ∑ e : Parisi.Edge V, g e.val := by
  calc ∑ e : Sym2 V, (if ¬ e.IsDiag then g e else 0)
      = ∑ e ∈ univ.filter (fun e : Sym2 V => ¬ e.IsDiag), g e :=
        (Finset.sum_filter _ _).symm
    _ = ∑ e : Parisi.Edge V, g e.val :=
        Finset.sum_subtype _ (fun e => by simp) g

private lemma gfes_offdiag {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ) :
    ∑ i, ∑ j, (if i = j then 0 else f i * f j) =
      2 * ∑ e : Parisi.Edge V, gfes_symF f e.val := by
  calc ∑ i, ∑ j, (if i = j then 0 else f i * f j)
      = ∑ p : V × V, (if p.1 = p.2 then 0 else f p.1 * f p.2) :=
        (Fintype.sum_prod_type (fun p : V × V => if p.1 = p.2 then 0 else f p.1 * f p.2)).symm
    _ = ∑ e : Sym2 V, ∑ p ∈ univ.filter (fun p : V × V => s(p.1, p.2) = e),
          (if p.1 = p.2 then 0 else f p.1 * f p.2) :=
        (Finset.sum_fiberwise univ (fun p : V × V => s(p.1, p.2)) _).symm
    _ = ∑ e : Sym2 V, (if ¬ e.IsDiag then 2 * gfes_symF f e else 0) :=
        Finset.sum_congr rfl fun e _ => gfes_fiber f e
    _ = ∑ e : Parisi.Edge V, 2 * gfes_symF f e.val :=
        gfes_sum_edge (fun e => 2 * gfes_symF f e)
    _ = 2 * ∑ e : Parisi.Edge V, gfes_symF f e.val := by
        rw [Finset.mul_sum]

public theorem GFEdgeSquare : Parisi.GFEdgeSquareStatement := by
  unfold Parisi.GFEdgeSquareStatement
  intro V _ _ σ τ
  have hf : ∀ i, (Parisi.sign (σ i) * Parisi.sign (τ i)) *
      (Parisi.sign (σ i) * Parisi.sign (τ i)) = 1 := by
    intro i
    calc (Parisi.sign (σ i) * Parisi.sign (τ i)) * (Parisi.sign (σ i) * Parisi.sign (τ i))
        = (Parisi.sign (σ i) * Parisi.sign (σ i)) * (Parisi.sign (τ i) * Parisi.sign (τ i)) := by
          ring
      _ = 1 := by rw [gfes_sign_sq, gfes_sign_sq, one_mul]
  simp only [gfes_edgeSign_mul]
  rw [gfes_sq_sum (fun i => Parisi.sign (σ i) * Parisi.sign (τ i)) hf,
    gfes_offdiag (fun i => Parisi.sign (σ i) * Parisi.sign (τ i))]

end Parisi.GuerraFinite.Proofs
