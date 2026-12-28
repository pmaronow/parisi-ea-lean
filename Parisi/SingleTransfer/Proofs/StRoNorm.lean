module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open Parisi

private lemma sign_sq_one (b : Bool) : Parisi.sign b ^ 2 = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma edgeSign_sq_one {V : Type} (σ : Spin V) (e : Edge V) :
    edgeSign σ e ^ 2 = 1 := by
  unfold edgeSign
  generalize e.val = s
  refine Sym2.inductionOn s (fun a b => ?_)
  simp only [Sym2.lift_mk]
  rw [mul_pow, sign_sq_one, sign_sq_one, one_mul]

private lemma torusK_bounds (d : Dim) (L : Side) (x y : Torus d L) :
    0 ≤ torusK d L x y ∧ torusK d L x y ≤ 1 := by
  have h0 : 1 ≤ d.val := by
    have := d.pos
    omega
  have h1 : (1 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast h0
  simp only [torusK]
  split_ifs
  · exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma edgeEntry_torus_bounds (d : Dim) (L : Side) (e : Edge (Torus d L)) :
    0 ≤ edgeEntry (torusK d L) e ∧ edgeEntry (torusK d L) e ≤ 1 := by
  unfold edgeEntry
  generalize e.val = s
  refine Sym2.inductionOn s (fun a b => ?_)
  simp only [Sym2.lift_mk]
  obtain ⟨h1, h2⟩ := torusK_bounds d L a b
  obtain ⟨h3, h4⟩ := torusK_bounds d L b a
  constructor <;> linarith

private lemma amp_feature_sq_le (p : Parameters) (d : Dim) (L : Side) (σ : ST.X d L)
    (i : ST.Col d L) :
    (amplitudes p (torusK d L) i * feature σ i) ^ 2 ≤ max p.t p.γ := by
  cases i with
  | inl a =>
    have hval : (amplitudes p (torusK d L) (Sum.inl a) * feature σ (Sum.inl a)) ^ 2
        = p.γ := by
      simp only [amplitudes, feature, Sum.elim_inl]
      rw [mul_pow, Real.sq_sqrt p.hγ.le, sign_sq_one, mul_one]
    rw [hval]
    exact le_max_right _ _
  | inr e =>
    have hE := edgeEntry_torus_bounds d L e
    have hval : (amplitudes p (torusK d L) (Sum.inr e) * feature σ (Sum.inr e)) ^ 2
        = p.t * edgeEntry (torusK d L) e := by
      simp only [amplitudes, feature, Sum.elim_inr]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg p.ht.le hE.1), edgeSign_sq_one, mul_one]
    rw [hval]
    have h2 : p.t * edgeEntry (torusK d L) e ≤ p.t * 1 :=
      mul_le_mul_of_nonneg_left hE.2 p.ht.le
    rw [mul_one] at h2
    exact h2.trans (le_max_left _ _)

public theorem StRoNorm : Parisi.StRoNormStatement := by
  unfold Parisi.StRoNormStatement
  intro p d L Z σ
  unfold Parisi.Local.sqNorm
  have key : ∀ i : ST.Col d L,
      (Parisi.ST.roCoeff p Z σ i) ^ 2 =
        if i ∈ Z then (amplitudes p (torusK d L) i * feature σ i) ^ 2 else 0 := by
    intro i
    by_cases h : i ∈ Z
    · simp [Parisi.ST.roCoeff, h]
    · simp [Parisi.ST.roCoeff, h]
  simp only [key]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  calc ∑ i ∈ Z, (amplitudes p (torusK d L) i * feature σ i) ^ 2
      ≤ ∑ _i ∈ Z, max p.t p.γ :=
        Finset.sum_le_sum (fun i _ => amp_feature_sq_le p d L σ i)
    _ = max p.t p.γ * (Z.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end Parisi.SingleTransfer.Proofs
