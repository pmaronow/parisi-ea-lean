module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.PC Parisi.Spatial

private noncomputable def zeroBlock {d : Dim} {L : Side} (B : Finset (Torus d L))
    (e : Env d L) : Noise (Torus d L) :=
  fun c => match c with
    | Sum.inl x => if x ∈ B then 0 else e.1 c
    | Sum.inr _ => e.1 c

private theorem profileEnergy_split {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (w : Noise V) (σ : Spin V) :
    profileEnergy p K w σ =
      (∑ x, Real.sqrt p.γ * w (Sum.inl x) * Parisi.sign (σ x)) +
        ∑ f : Edge V, Real.sqrt (p.t * edgeEntry K f) * w (Sum.inr f) * edgeSign σ f := by
  simp only [profileEnergy, amplitudeEnergy, Fintype.sum_sum_type, amplitudes, feature,
    Sum.elim_inl, Sum.elim_inr]

private theorem profileEnergy_diff {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (w₁ w₂ : Noise V) (σ : Spin V)
    (h : ∀ f : Edge V, w₁ (Sum.inr f) = w₂ (Sum.inr f)) :
    profileEnergy p K w₁ σ - profileEnergy p K w₂ σ =
      ∑ x, Real.sqrt p.γ * (w₁ (Sum.inl x) - w₂ (Sum.inl x)) * Parisi.sign (σ x) := by
  have hE : (∑ f : Edge V, Real.sqrt (p.t * edgeEntry K f) * w₁ (Sum.inr f) * edgeSign σ f) =
      ∑ f : Edge V, Real.sqrt (p.t * edgeEntry K f) * w₂ (Sum.inr f) * edgeSign σ f :=
    Finset.sum_congr rfl fun f _ => by rw [h f]
  rw [profileEnergy_split, profileEnergy_split, hE, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem sum_univ_eq_sum_subtype {V : Type} [Fintype V] (B : Finset V) (F : V → ℝ)
    (hF : ∀ x, x ∉ B → F x = 0) : ∑ x, F x = ∑ x : B, F x.1 := by
  rw [Finset.sum_coe_sort B F]
  exact (Finset.sum_subset (Finset.subset_univ B) fun x _ hx => hF x hx).symm

private theorem scaleAt_inl_mem {d : Dim} {L : Side} (p : Parameters) (B : Finset (Torus d L))
    (y : B → ℝ) (x : B) :
    scaleAt p B y (Sum.inl x.1) = -(Real.log (tau d * y x)) / (2 * Real.sqrt p.γ) := by
  simp [scaleAt, x.2]

private theorem scaleAt_inl_nmem {d : Dim} {L : Side} (p : Parameters) (B : Finset (Torus d L))
    (y : B → ℝ) (x : Torus d L) (hx : x ∉ B) : scaleAt p B y (Sum.inl x) = 0 := by
  simp [scaleAt, hx]

private theorem scaleAt_inr {d : Dim} {L : Side} (p : Parameters) (B : Finset (Torus d L))
    (y : B → ℝ) (f : Edge (Torus d L)) : scaleAt p B y (Sum.inr f) = 0 := rfl

private theorem expH0_eq {d : Dim} {L : Side} (p : Parameters) (i : System)
    (B : Finset (Torus d L)) (e : Env d L) (σ : Spin (Torus d L)) :
    expH0 p i B e σ = profileEnergy p (torusK d L) (zeroBlock B e) σ +
      Real.log (extra (amp d L i B) e.2 σ) := rfl

private theorem ham_sub {d : Dim} {L : Side} (p : Parameters) (B : Finset (Torus d L))
    (i : System) (e : Env d L) (y : B → ℝ) (σ : Spin (Torus d L)) :
    (auxSpin p (torusK d L) (amp d L i B)).hamiltonian (move (scaleAt p B y) e) σ -
        expH0 p i B e σ =
      ∑ x : B, Real.sqrt p.γ * (e.1 (Sum.inl x.1) + scaleAt p B y (Sum.inl x.1)) *
        Parisi.sign (σ x.1) := by
  have h1 : (auxSpin p (torusK d L) (amp d L i B)).hamiltonian (move (scaleAt p B y) e) σ =
      profileEnergy p (torusK d L) (e.1 + scaleAt p B y) σ +
        Real.log (extra (amp d L i B) e.2 σ) := rfl
  have hd := profileEnergy_diff p (torusK d L) (e.1 + scaleAt p B y) (zeroBlock B e) σ
    (fun f => by simp [zeroBlock, scaleAt_inr])
  have hsum : ∑ x, Real.sqrt p.γ *
      ((e.1 + scaleAt p B y) (Sum.inl x) - zeroBlock B e (Sum.inl x)) * Parisi.sign (σ x) =
      ∑ x : B, Real.sqrt p.γ * (e.1 (Sum.inl x.1) + scaleAt p B y (Sum.inl x.1)) *
        Parisi.sign (σ x.1) := by
    rw [sum_univ_eq_sum_subtype B]
    · exact Finset.sum_congr rfl fun x _ => by simp [zeroBlock, x.2]
    · intro x hx
      simp [zeroBlock, hx, scaleAt_inl_nmem p B y x hx]
  rw [h1, expH0_eq]
  linarith [hd, hsum]

private theorem exp_neg_factor (s u c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    Real.exp (-(s * (u + -(Real.log c) / (2 * s)))) =
      Real.exp (s * (u + -(Real.log c) / (2 * s))) * (c * Real.exp (-2 * s * u)) := by
  have h2 : -2 * (s * (u + -(Real.log c) / (2 * s))) = -2 * s * u + Real.log c := by
    field_simp
    ring
  have h3 : -(s * (u + -(Real.log c) / (2 * s))) =
      s * (u + -(Real.log c) / (2 * s)) + -2 * (s * (u + -(Real.log c) / (2 * s))) := by
    ring
  rw [h3, Real.exp_add, h2, Real.exp_add, Real.exp_log hc]
  ring

private theorem factor_eq {d : Dim} {L : Side} (p : Parameters) (B : Finset (Torus d L))
    (e : Env d L) (y : B → ℝ) (hy : ∀ x, 0 < y x) (σ : Spin (Torus d L)) (x : B) :
    Real.exp (Real.sqrt p.γ * (e.1 (Sum.inl x.1) + scaleAt p B y (Sum.inl x.1)) *
        Parisi.sign (σ x.1)) =
      Real.exp (Real.sqrt p.γ * (e.1 (Sum.inl x.1) + scaleAt p B y (Sum.inl x.1))) *
        (if x.1 ∈ expNeg B σ then expPoint p B e y x else 1) := by
  have hs : 0 < Real.sqrt p.γ := Real.sqrt_pos.mpr p.hγ
  have htau : 0 < tau d := Real.exp_pos _
  have hc : 0 < tau d * y x := mul_pos htau (hy x)
  have hmem : x.1 ∈ expNeg B σ ↔ σ x.1 = false := by simp [expNeg, x.2]
  rw [scaleAt_inl_mem p B y x]
  by_cases h : σ x.1 = true
  · have hn : x.1 ∉ expNeg B σ := by
      rw [hmem]
      simp [h]
    simp only [hn, ↓reduceIte, mul_one, h]
    simp [Parisi.sign]
  · have h' : σ x.1 = false := by simpa using h
    simp only [hmem.mpr h', ↓reduceIte, h']
    have hsg : Parisi.sign false = -1 := by simp [Parisi.sign]
    rw [hsg, mul_neg_one]
    simp only [expPoint, field]
    exact exp_neg_factor _ _ _ hs hc

public theorem PCExpShift : Parisi.PCExpShiftStatement := by
  intro p d L B i e y hy
  dsimp only
  refine ⟨Real.exp (∑ x : B, Real.sqrt p.γ * (e.1 (Sum.inl x.1) + scaleAt p B y (Sum.inl x.1))),
    Real.exp_pos _, fun σ => ?_⟩
  have hEq : (auxSpin p (torusK d L) (amp d L i B)).hamiltonian (move (scaleAt p B y) e) σ =
      expH0 p i B e σ + ∑ x : B,
        Real.sqrt p.γ * (e.1 (Sum.inl x.1) + scaleAt p B y (Sum.inl x.1)) *
          Parisi.sign (σ x.1) := by
    linarith [ham_sub p B i e y σ]
  rw [hEq, Real.exp_add]
  simp only [Real.exp_sum, factor_eq p B e y hy σ, expPart]
  rw [Finset.prod_mul_distrib]
  ring

end Parisi.PinCoefficients.Proofs
