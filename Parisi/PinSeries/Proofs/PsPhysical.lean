module
public import Parisi.PinSeries.Statements.Boxes

open scoped Classical

namespace Parisi.PinSeries.Proofs

private lemma sign_sq_one (s : Bool) : Parisi.sign s ^ 2 = 1 := by
  cases s <;> simp [Parisi.sign]

private lemma edgeSign_sq_one {V : Type} (σ : Parisi.Spin V) (e : Parisi.Edge V) :
    Parisi.edgeSign σ e ^ 2 = 1 := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | h a b => simp [Parisi.edgeSign, mul_pow, sign_sq_one]

private lemma edgeEntry_nonneg {V : Type} {K : Parisi.Profile V}
    (hK : Parisi.ValidProfile K) (e : Parisi.Edge V) : 0 ≤ Parisi.edgeEntry K e := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | h a b =>
    have h1 := hK.2.1 a b
    have h2 := hK.2.1 b a
    simp [Parisi.edgeEntry]
    linarith

private lemma site_term {d : Parisi.Dim} {L : Parisi.Side} (p : Parisi.Parameters)
    (K : Parisi.Spatial.Mat d L) (σ : Parisi.PsSpin d L) (B : Finset (Parisi.Torus d L))
    (x : Parisi.Torus d L) :
    (if Parisi.psTouch B (Sum.inl x) then Parisi.psPhysical p K σ (Sum.inl x) ^ 2 else 0)
      = if x ∈ B then p.γ else 0 := by
  by_cases h : x ∈ B
  · have h' : Parisi.psTouch B (Sum.inl x) := h
    simp only [h', h, ↓reduceIte]
    simp only [Parisi.psPhysical, Parisi.amplitudes, Parisi.feature, Sum.elim_inl,
      mul_pow, Real.sq_sqrt p.hγ.le, sign_sq_one, mul_one]
  · have h' : ¬ Parisi.psTouch B (Sum.inl x) := h
    simp only [h', h, ↓reduceIte]

private lemma edge_term {d : Parisi.Dim} {L : Parisi.Side} (p : Parisi.Parameters)
    (K : Parisi.Spatial.Mat d L) (hK : Parisi.ValidProfile K) (σ : Parisi.PsSpin d L)
    (B : Finset (Parisi.Torus d L)) (e : Parisi.Edge (Parisi.Torus d L)) :
    (if Parisi.psTouch B (Sum.inr e) then Parisi.psPhysical p K σ (Sum.inr e) ^ 2 else 0)
      = p.t * (if ∃ x ∈ B, x ∈ e.val then Parisi.edgeEntry K e else 0) := by
  have hw := edgeEntry_nonneg hK e
  by_cases h : ∃ x ∈ B, x ∈ e.val
  · have h' : Parisi.psTouch B (Sum.inr e) := h
    have ht : 0 ≤ p.t * Parisi.edgeEntry K e := mul_nonneg p.ht.le hw
    simp only [h', h, ↓reduceIte]
    simp only [Parisi.psPhysical, Parisi.amplitudes, Parisi.feature, Sum.elim_inr,
      mul_pow, Real.sq_sqrt ht, edgeSign_sq_one, mul_one]
  · have h' : ¬ Parisi.psTouch B (Sum.inr e) := h
    simp only [h', h, ↓reduceIte, mul_zero]

public theorem PsPhysical : Parisi.PsPhysicalStatement := by
  intro hRow hMask p d L K hK hrow B σ
  have hmask := hMask hRow d L K hK hrow B
  rw [Fintype.sum_sum_type]
  have hs : (∑ x : Parisi.Torus d L,
      if Parisi.psTouch B (Sum.inl x) then Parisi.psPhysical p K σ (Sum.inl x) ^ 2 else 0)
        = (B.card : ℝ) * p.γ := by
    rw [Finset.sum_congr rfl (fun x _ => site_term p K σ B x)]
    simp [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hedge : (∑ e : Parisi.Edge (Parisi.Torus d L),
      if Parisi.psTouch B (Sum.inr e) then Parisi.psPhysical p K σ (Sum.inr e) ^ 2 else 0)
        ≤ p.t * (B.card : ℝ) := by
    rw [Finset.sum_congr rfl (fun e _ => edge_term p K hK σ B e), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hmask p.ht.le
  have key : (B.card : ℝ) * (p.t + p.γ) = (B.card : ℝ) * p.γ + p.t * (B.card : ℝ) := by
    ring
  rw [key]
  linarith [hs, hedge]

end Parisi.PinSeries.Proofs
