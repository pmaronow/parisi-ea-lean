module
public import Parisi.GibbsSpecification.Statements.Finite
public import Parisi.Vendor.Spin.SpinGlassOrder.Specification

namespace Parisi.GibbsSpecification.Proofs

private theorem resample_off {d : Dim} (A : Finset (Lattice d)) (t : Spin A)
    (ζ : Spin (Lattice d)) (x : Lattice d) (hx : x ∉ A) :
    SpinGlass.resample A t ζ x = ζ x := by
  simp [SpinGlass.resample, hx]

private theorem resample_mem_cylinder {d : Dim} (A : Finset (Lattice d)) (s t : Spin A)
    (ζ : Spin (Lattice d)) : SpinGlass.resample A t ζ ∈ cylinder A s ↔ t = s := by
  show (∀ i : A, SpinGlass.resample A t ζ i = s i) ↔ t = s
  constructor
  · intro h
    funext i
    simpa [SpinGlass.resample] using h i
  · intro h
    subst h
    intro i
    simp [SpinGlass.resample]

private theorem resample_eq_fun {d : Dim} (A : Finset (Lattice d)) (u : Spin A)
    (σ : Spin (Lattice d)) :
    (fun x : Lattice d => if h : x ∈ A then u ⟨x, h⟩ else σ x) =
      SpinGlass.resample A u σ := by
  funext x
  by_cases h : x ∈ A <;> simp [SpinGlass.resample, h]

private theorem specification_eq {d : Dim} (p : Parameters) (ω : Disorder d (Lattice d))
    (A : Finset (Lattice d)) (ζ : Spin (Lattice d)) (s : Spin A) :
    Parisi.specification p ω A ζ s =
      Real.exp (localEnergy p ω A (SpinGlass.resample A s ζ)) /
        ∑ u : Spin A, Real.exp (localEnergy p ω A (SpinGlass.resample A u ζ)) := by
  simp only [Parisi.specification, resample_eq_fun]

private theorem div_sum_irrel {β : Type} (I : Fintype β) [J : Fintype β] (x : ℝ) (f : β → ℝ) :
    x / @Finset.sum β ℝ _ (@Finset.univ β I) f =
      x / @Finset.sum β ℝ _ (@Finset.univ β J) f := by
  rw [Subsingleton.elim I J]

public theorem GSUpdate : Parisi.GSUpdateStatement := by
  unfold Parisi.GSUpdateStatement
  intro hE p d A s D hD ω σ
  unfold Parisi.GSLatticeEnergyStatement at hE
  have hLoc : ∀ ζ : Spin (Lattice d),
      SpinGlass.localExponent A (gsPad p (gsLatticeStep d) ω) ζ = localEnergy p ω A ζ :=
    fun ζ => hE p d A ω ζ
  have hD2 : ∀ τ₁ τ₂ : Spin (Lattice d), (∀ x ∉ A, τ₁ x = τ₂ x) → (τ₁ ∈ D ↔ τ₂ ∈ D) := hD
  rw [SpinGlass.gibbsUpdate_integral]
  simp only [hLoc]
  by_cases hσ : σ ∈ D
  · rw [Set.indicator_of_mem hσ]
    simp only [specification_eq]
    have hterm : ∀ t : Spin A,
        gsProbe A s D (SpinGlass.resample A t σ) = if t = s then 1 else 0 := by
      intro t
      by_cases ht : t = s
      · rw [show (if t = s then (1 : ℝ) else 0) = 1 by simp [ht]]
        show (cylinder A s ∩ D).indicator (fun _ => (1 : ℝ)) (SpinGlass.resample A t σ) = 1
        have hres : SpinGlass.resample A t σ ∈ D :=
          (hD2 (SpinGlass.resample A t σ) σ (fun x hx => resample_off A t σ x hx)).mpr hσ
        exact Set.indicator_of_mem
          (show SpinGlass.resample A t σ ∈ cylinder A s ∩ D from
            ⟨(resample_mem_cylinder A s t σ).mpr ht, hres⟩) _
      · rw [show (if t = s then (1 : ℝ) else 0) = 0 by simp [ht]]
        show (cylinder A s ∩ D).indicator (fun _ => (1 : ℝ)) (SpinGlass.resample A t σ) = 0
        apply Set.indicator_of_notMem
        intro h
        exact ht ((resample_mem_cylinder A s t σ).mp h.1)
    have hs : gsProbe A s D (SpinGlass.resample A s σ) = 1 := by
      rw [hterm s]
      simp
    rw [Finset.sum_eq_single (f := fun t : Spin A =>
        Real.exp (localEnergy p ω A (SpinGlass.resample A t σ)) *
          gsProbe A s D (SpinGlass.resample A t σ)) s]
    · rw [hs, mul_one]
      exact div_sum_irrel _ _ _
    · intro t _ ht
      have hz : gsProbe A s D (SpinGlass.resample A t σ) = 0 := by
        rw [hterm t]
        simp [ht]
      simp only [hz, mul_zero]
    · intro h
      simp at h
  · rw [Set.indicator_of_notMem hσ]
    have hz : ∀ t : Spin A, gsProbe A s D (SpinGlass.resample A t σ) = 0 := by
      intro t
      show (cylinder A s ∩ D).indicator (fun _ => (1 : ℝ)) (SpinGlass.resample A t σ) = 0
      apply Set.indicator_of_notMem
      intro h
      exact hσ ((hD2 (SpinGlass.resample A t σ) σ (fun x hx => resample_off A t σ x hx)).mp h.2)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_div]

end Parisi.GibbsSpecification.Proofs
