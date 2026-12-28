module
public import Parisi.Heat.Statements.Product
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Parisi.Heat.Proofs

private theorem slice_hasDerivAt {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (q : I → ℝ) (i : I) (r : Parisi.Heat.Rest i → ℝ)
    (hd : ∀ y, HasDerivAt (Parisi.Heat.line q i r) (Pi.single i 1) y) (y : ℝ) :
    HasDerivAt (Parisi.Heat.slice f q i r)
      (fderiv ℝ f (Parisi.Heat.line q i r y) (Pi.single i 1)) y := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1 : HasFDerivAt f (fderiv ℝ f (Parisi.Heat.line q i r y)) (Parisi.Heat.line q i r y) :=
    (hfd (Parisi.Heat.line q i r y)).hasFDerivAt
  exact h1.comp_hasDerivAt y (hd y)

private theorem fderiv_line_hasDerivAt {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (q : I → ℝ) (i : I) (r : Parisi.Heat.Rest i → ℝ)
    (hd : ∀ y, HasDerivAt (Parisi.Heat.line q i r) (Pi.single i 1) y) (y : ℝ) :
    HasDerivAt (fun t => fderiv ℝ f (Parisi.Heat.line q i r t))
      (fderiv ℝ (fderiv ℝ f) (Parisi.Heat.line q i r y) (Pi.single i 1)) y := by
  have hC1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdf : Differentiable ℝ (fderiv ℝ f) := hC1.differentiable (by norm_num)
  have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (Parisi.Heat.line q i r y))
      (Parisi.Heat.line q i r y) :=
    (hdf (Parisi.Heat.line q i r y)).hasFDerivAt
  exact h1.comp_hasDerivAt y (hd y)

public theorem SliceCalculus : Parisi.Heat.SliceCalculusStatement := by
  intro I _ _ f hf q i r hl hd
  have hderiv : ∀ y, deriv (Parisi.Heat.slice f q i r) y =
      fderiv ℝ f (Parisi.Heat.line q i r y) (Pi.single i 1) :=
    fun y => (slice_hasDerivAt f hf q i r hd y).deriv
  refine ⟨?_, hderiv, ?_⟩
  · exact hf.comp hl
  · have hfun : deriv (Parisi.Heat.slice f q i r) =
        fun y => fderiv ℝ f (Parisi.Heat.line q i r y) (Pi.single i 1) := funext hderiv
    rw [hfun]
    funext t
    have hc := fderiv_line_hasDerivAt f hf q i r hd t
    have hu : HasDerivAt (fun _ : ℝ => (Pi.single i (1 : ℝ) : I → ℝ)) 0 t :=
      hasDerivAt_const t _
    refine (hc.clm_apply hu).deriv.trans ?_
    simp only [map_zero, add_zero, Parisi.Heat.slice, Parisi.Heat.pureSecond,
      Parisi.Local.secondDir]

end Parisi.Heat.Proofs
