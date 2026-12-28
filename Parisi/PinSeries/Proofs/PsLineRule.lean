module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

open Parisi

private lemma psStep_hasDerivAt {I : Type} [Fintype I] [DecidableEq I]
    (z : I → ℝ) (j : I) : HasDerivAt (psStep z j) (Pi.single j (1 : ℝ)) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => t • (Pi.single j (1 : ℝ) : I → ℝ))
      (Pi.single j (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : I → ℝ)
  exact h0.const_add z

private lemma psStep_comp_hasDerivAt {I : Type} [Fintype I] [DecidableEq I]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : (I → ℝ) → G) (z : I → ℝ) (j : I) (hd : DifferentiableAt ℝ φ z) :
    HasDerivAt (fun t => φ (psStep z j t)) (fderiv ℝ φ z (Pi.single j (1 : ℝ))) 0 := by
  have hz : psStep z j 0 = z := by simp [psStep]
  have hl : HasFDerivAt φ (fderiv ℝ φ z) (psStep z j 0) := by
    rw [hz]
    exact hd.hasFDerivAt
  exact hl.comp_hasDerivAt 0 (psStep_hasDerivAt z j)

private lemma first_identity {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (g : (I → ℝ) → I → ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ∀ z j, HasDerivAt (fun t => f (psStep z j t)) (g z j) 0) :
    ∀ z j, fderiv ℝ f z (Pi.single j (1 : ℝ)) = g z j := by
  intro z j
  have hd : DifferentiableAt ℝ f z :=
    (hf.differentiable (by norm_num)) z
  exact (psStep_comp_hasDerivAt f z j hd).unique (hg z j)

private lemma second_identity {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (g h : (I → ℝ) → I → ℝ) (hf : ContDiff ℝ 2 f)
    (h1 : ∀ z j, fderiv ℝ f z (Pi.single j (1 : ℝ)) = g z j)
    (hh : ∀ z j, HasDerivAt (fun t => g (psStep z j t) j) (h z j) 0) :
    ∀ z j, Parisi.Local.secondDir f z (Pi.single j (1 : ℝ)) = h z j := by
  intro z j
  have hF : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hline := psStep_comp_hasDerivAt (fderiv ℝ f) z j (hF z)
  have hc : HasDerivAt (fun t => fderiv ℝ f (psStep z j t))
      (fderiv ℝ (fderiv ℝ f) z (Pi.single j (1 : ℝ))) 0 := hline
  have hpair : HasDerivAt (fun t => fderiv ℝ f (psStep z j t) (Pi.single j (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ f) z (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ))) 0 := by
    have := hc.clm_apply (hasDerivAt_const (0 : ℝ) (Pi.single j (1 : ℝ)))
    exact this.congr_deriv (by simp)
  have e : (fun t => fderiv ℝ f (psStep z j t) (Pi.single j (1 : ℝ)))
      = (fun t => g (psStep z j t) j) :=
    funext fun t => h1 (psStep z j t) j
  have hh' : HasDerivAt (fun t => fderiv ℝ f (psStep z j t) (Pi.single j (1 : ℝ)))
      (h z j) 0 := by
    rw [e]
    exact hh z j
  exact hpair.unique hh'

public theorem PsLineRule : Parisi.PsLineRuleStatement := by
  intro I _ _ f g h hf hg hh
  have h1 := first_identity f g hf hg
  exact fun z j => ⟨h1 z j, second_identity f g h hf h1 hh z j⟩

end Parisi.PinSeries.Proofs
