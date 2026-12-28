module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

private lemma coord_contDiff {I : Type} [Fintype I] (i : I) :
    ContDiff ℝ 2 (fun z : I → ℝ => z i) := by
  fun_prop

private lemma lin_contDiff {I : Type} [Fintype I] (a : I → ℝ) :
    ContDiff ℝ 2 (fun z : I → ℝ => Parisi.Local.lin a z) := by
  unfold Parisi.Local.lin
  exact ContDiff.sum fun i _ => contDiff_const.mul (coord_contDiff i)

private lemma psZ_contDiff {I S : Type} [Fintype I] [Fintype S] (A : S → I → ℝ)
    (w : S → ℝ) :
    ContDiff ℝ 2 (fun z : I → ℝ => Parisi.psZ A w z) := by
  unfold Parisi.psZ
  exact ContDiff.sum fun h _ => contDiff_const.mul (lin_contDiff (A h)).exp

private lemma psZ_log_contDiff {I S : Type} [Fintype I] [Fintype S] (A : S → I → ℝ)
    (w : S → ℝ) (hpos : ∀ z : I → ℝ, 0 < Parisi.psZ A w z) :
    ContDiff ℝ 2 (fun z : I → ℝ => Real.log (Parisi.psZ A w z)) :=
  (psZ_contDiff A w).log (fun z => (hpos z).ne')

public theorem PsSmooth : Parisi.PsSmoothStatement := by
  unfold Parisi.PsSmoothStatement
  intro hZ I S _ _ P hP
  unfold Parisi.PsBlock.valid at hP
  obtain ⟨hw, hv⟩ := hP
  unfold Parisi.PsBlock.f
  have hLw := psZ_log_contDiff P.A P.w (fun z => hZ I S P.A P.w hw z)
  have hLv := psZ_log_contDiff P.A P.v (fun z => hZ I S P.A P.v hv z)
  exact ((((lin_contDiff P.u).add (contDiff_const.mul hLw)).add
    (contDiff_const.mul hLv))).exp

end Parisi.PinSeries.Proofs
