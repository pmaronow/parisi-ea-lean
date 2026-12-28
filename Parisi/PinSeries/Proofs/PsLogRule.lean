module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

open Parisi

private theorem psStep_zero_eq {I : Type} [DecidableEq I] (z : I → ℝ) (j : I) :
    psStep z j 0 = z := by
  simp [psStep]

private theorem psZ_hasDerivAt {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (j : I)
    (hraw : PsRawDerivStatement) :
    HasDerivAt (fun t => psZ A w (psStep z j t)) (psRaw A w z j 1) 0 := by
  have h : HasDerivAt (fun t => psRaw A w (psStep z j t) j 0) (psRaw A w z j 1) 0 :=
    hraw I S A w z j 0
  have e : (fun t => psZ A w (psStep z j t)) = (fun t => psRaw A w (psStep z j t) j 0) := by
    funext t
    simp [psZ, psRaw]
  rw [e]
  exact h

public theorem PsLogRule : Parisi.PsLogRuleStatement := by
  unfold PsLogRuleStatement PsLogDerivStatement
  intro hpos hraw I S _ _ _ A w hw z j
  have hz : 0 < psZ A w z := hpos I S A w hw z
  have hZne : psZ A w z ≠ 0 := hz.ne'
  have hstep0 : psStep z j 0 = z := psStep_zero_eq z j
  have hZ : HasDerivAt (fun t => psZ A w (psStep z j t)) (psRaw A w z j 1) 0 :=
    psZ_hasDerivAt A w z j hraw
  have hne : psZ A w (psStep z j 0) ≠ 0 := by
    rw [hstep0]
    exact hZne

  have h1 : HasDerivAt (fun t => Real.log (psZ A w (psStep z j t)))
      (psRaw A w z j 1 / psZ A w z) 0 := by
    have h := hZ.log hne
    simpa [hstep0] using h

  have hN : HasDerivAt (fun t => psRaw A w (psStep z j t) j 1) (psRaw A w z j 2) 0 :=
    hraw I S A w z j 1
  have h2 : HasDerivAt (fun t => psRaw A w (psStep z j t) j 1 / psZ A w (psStep z j t))
      (psVar A w z j) 0 := by
    have h := hN.div hZ hne
    simp only [hstep0] at h
    convert h using 1
    unfold psVar psMean
    field_simp
  exact ⟨h1, h2⟩

end Parisi.PinSeries.Proofs
