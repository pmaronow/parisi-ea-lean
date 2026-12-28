module
public import Parisi.Concavity.Statements.Calculus
public import Parisi.Vendor.BL.SpinGlassOrder.VarianceConcavity

namespace Parisi.Concavity.Proofs

private theorem ccSum_mem {V : Type} [Fintype V] [DecidableEq V] {h : V → ℝ}
    (hh : ∀ i, 0 ≤ h i) {s : Parisi.Edge V → ℝ} (hs : ∀ e, 0 ≤ s e) :
    Sum.elim h s ∈ SpinGlass.varianceDomain (Parisi.Features V) := by
  show ∀ i, 0 ≤ Sum.elim h s i
  rintro (v | e)
  · exact hh v
  · exact hs e

private theorem ccSum_combine {V : Type} (h : V → ℝ) (s w : Parisi.Edge V → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    a • Sum.elim h s + b • Sum.elim h w = Sum.elim h (a • s + b • w) := by
  funext i
  rcases i with v | e
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
    rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr]

private theorem ccConcave_helper {V : Type} [Fintype V] [DecidableEq V] (h : V → ℝ)
    (hh : ∀ i, 0 ≤ h i) (F : (Parisi.Edge V → ℝ) → ℝ)
    (hF : ∀ s : Parisi.Edge V → ℝ, F s = SpinGlass.monomialPressure (Parisi.ccSites V) (Sum.elim h s))
    (hd : ConcaveOn ℝ (SpinGlass.varianceDomain (Parisi.Features V))
      (SpinGlass.monomialPressure (Parisi.ccSites V))) :
    ConcaveOn ℝ {s : Parisi.Edge V → ℝ | ∀ e, 0 ≤ s e} F := by
  refine ⟨?_, ?_⟩
  · intro s hs w hw a b ha hb _
    have hs' : ∀ e, 0 ≤ s e := hs
    have hw' : ∀ e, 0 ≤ w e := hw
    show ∀ e, 0 ≤ (a • s + b • w) e
    intro e
    change 0 ≤ a * s e + b * w e
    exact add_nonneg (mul_nonneg ha (hs' e)) (mul_nonneg hb (hw' e))
  · intro s hs w hw a b ha hb hab
    have hs' : ∀ e, 0 ≤ s e := hs
    have hw' : ∀ e, 0 ≤ w e := hw
    have key := hd.2 (ccSum_mem hh hs') (ccSum_mem hh hw') ha hb hab
    rw [ccSum_combine h s w hab] at key
    rw [hF s, hF w, hF (a • s + b • w)]
    simpa only [smul_eq_mul] using key

public theorem CcConcaveAdapter : Parisi.CcConcaveAdapterStatement := by
  unfold Parisi.CcConcaveAdapterStatement Parisi.CcConcaveStatement
  intro hp V _ _ h hh
  have hfree : ∀ s : Parisi.Edge V → ℝ,
      Parisi.Local.free h s = SpinGlass.monomialPressure (Parisi.ccSites V) (Sum.elim h s) :=
    fun s => (hp V h s).2
  exact ccConcave_helper h hh (Parisi.Local.free h) hfree
    (SpinGlass.physicalHeat V (Parisi.Features V) (Parisi.ccSites V)).1

end Parisi.Concavity.Proofs
