module
public import Parisi.CavityApproximation.Statements.Moments

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private lemma caF_eq_terminal_add_log {n : ℕ} (h : ℝ) (y : Parisi.CaVec n)
    (hF : Parisi.caFactorLogStatement) (hn : 0 < n) :
    Parisi.caF h y = Parisi.Cascade.terminal h + Real.log (Parisi.caM h y) :=
  hF n hn h y

public theorem caSampleInt : Parisi.caSampleIntStatement := by
  intro hF hL n hn μ _ h K hb
  have hlog : Integrable (fun y => Real.log (Parisi.caM h y)) μ :=
    hL (Parisi.CaVec n) μ (Parisi.caM h) K hb
  have hpt : ∀ y, Parisi.caF h y = Parisi.Cascade.terminal h + Real.log (Parisi.caM h y) :=
    fun y => caF_eq_terminal_add_log h y hF hn
  have hfun : Parisi.caF h = fun y => Parisi.Cascade.terminal h + Real.log (Parisi.caM h y) :=
    funext hpt
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (integrable_const (μ := μ) (Parisi.Cascade.terminal h)).add hlog
  · simp only [hpt]
    rw [integral_add (integrable_const (μ := μ) (Parisi.Cascade.terminal h)) hlog,
      integral_const, probReal_univ, one_smul]

end Parisi.CavityApproximation.Proofs
