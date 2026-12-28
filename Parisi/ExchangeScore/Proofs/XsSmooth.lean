module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

private theorem energy_coord_contDiff {d : Dim} {L : Side} (h : XsH d L) (c : XsSpin d L) :
    ContDiff ℝ 2 (fun y : XsY d L => xsEnergy h y c) := by
  show ContDiff ℝ 2 (fun y : XsY d L => (∑ j, y j * feature c j) + h c)
  refine ContDiff.add ?_ contDiff_const
  exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).mul contDiff_const

private theorem weight_contDiff {d : Dim} {L : Side} (B : Finset (Torus d L))
    (h : XsH d L) (c : XsSpin d L) :
    ContDiff ℝ 2 (fun y : XsY d L => xsWeight B (xsEnergy h y) c) := by
  by_cases hc : c ∈ pinEvent B
  · have hfun : (fun y : XsY d L => xsWeight B (xsEnergy h y) c) =
        fun y => Real.exp (xsEnergy h y c) := by
      funext y
      simp [xsWeight, hc]
    rw [hfun]
    exact Real.contDiff_exp.comp (energy_coord_contDiff h c)
  · have hfun : (fun y : XsY d L => xsWeight B (xsEnergy h y) c) = fun _ => 0 := by
      funext y
      simp [xsWeight, hc]
    rw [hfun]
    exact contDiff_const

private theorem norm_contDiff {d : Dim} {L : Side} (B : Finset (Torus d L)) (h : XsH d L) :
    ContDiff ℝ 2 (fun y : XsY d L => xsZ B (xsEnergy h y)) := by
  show ContDiff ℝ 2 (fun y : XsY d L => ∑ c, xsWeight B (xsEnergy h y) c)
  exact ContDiff.sum fun c _ => weight_contDiff B h c

private theorem quot_contDiff {d : Dim} {L : Side} (B : Finset (Torus d L))
    (hB : xsMassLaw B) (h : XsH d L) (c : XsSpin d L) :
    ContDiff ℝ 2 (fun y : XsY d L => xsQ B (xsEnergy h y) c) := by
  have hq : (fun y : XsY d L => xsQ B (xsEnergy h y) c) =
      fun y => xsWeight B (xsEnergy h y) c / xsZ B (xsEnergy h y) := rfl
  rw [hq]
  exact (weight_contDiff B h c).div (norm_contDiff B h)
    (fun y => ((hB (xsEnergy h y)).1).ne')

private theorem sum_contDiff {d : Dim} {L : Side} (B : Finset (Torus d L))
    (hB : xsMassLaw B) (h : XsH d L) (n : ℕ) (g : (Fin n → XsSpin d L) → ℝ) :
    ContDiff ℝ 2 (fun y : XsY d L =>
      ∑ c : Fin n → XsSpin d L, g c * ∏ a, xsQ B (xsEnergy h y) (c a)) := by
  refine ContDiff.sum fun c _ => ContDiff.mul contDiff_const ?_
  exact contDiff_prod (t := Finset.univ) (f := fun a y => xsQ B (xsEnergy h y) (c a))
    fun a _ => quot_contDiff B hB h (c a)

public theorem XsSmooth : Parisi.XsSmoothStatement := by
  unfold Parisi.XsSmoothStatement
  intro d L B hB hF h n U hU
  unfold xsFormula at hF
  have hfun : xsEval B h U = fun y : XsY d L =>
      ∑ c : Fin n → XsSpin d L, U (xsExtend c) * ∏ a, xsQ B (xsEnergy h y) (c a) :=
    funext fun y => hF (xsEnergy h y) n U hU
  rw [hfun]
  exact sum_contDiff B hB h n (fun c => U (xsExtend c))

end Parisi.ExchangeScore.Proofs
