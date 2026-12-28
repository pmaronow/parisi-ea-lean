-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.CHEN.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GVD030.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT001.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT002.Main

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.CHEN002

open MeasureTheory Set
open SpinGlass SpinGlass.BP.GRID0

noncomputable section

private theorem bondUnit_empty (e : Bond Unit) : False :=
  e.property (Sym2.isDiag_of_subsingleton e.val)

private theorem diracGridPotential_eq_gridValue (t γ : ℝ) (q : Icc (0 : ℝ) 1)
    (s : ℝ) (b : Bond Unit → ℝ) (x : Unit → ℝ) :
    (SpinGlass.BP.CHEN.diracGridTrial t γ q).potential b s x =
      gridValue t (orderDirac q) (s :: ([0, (q : ℝ), 1].filter fun r => s < r)) (x ()) := by
  have hb : b = fun _ : Bond Unit => 0 := by
    funext e
    exact bondUnit_empty e |>.elim
  unfold Trial.potential SpinGlass.BP.CHEN.diracGridTrial
  rw [hb, SpinGlass.W.GVD030.finiteGridValue_zero_bonds]
  simp [Trial.tailAt]

private theorem cumulative_orderDirac (q : Icc (0 : ℝ) 1) (s : ℝ) :
    cumulative (orderDirac q) s = if (q : ℝ) ≤ s then 1 else 0 := by
  have hData := SpinGlass.W.WIT001.main q q
  have hmix := hData.1
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hc := (hData.2 0 hzero).1 s
  rw [hmix] at hc
  simpa using hc

private theorem gridValue_cons_cons (t : ℝ) (η : OrderParameter) (u v : ℝ)
    (levels : List ℝ) (hStep : 0 ≤ t * (v - u)) :
    gridValue t η (u :: v :: levels) =
      scalarGaussianTilt (cumulative η u) (Real.toNNReal (t * (v - u)))
        (gridValue t η (v :: levels)) := by
  funext x
  rw [scalarGaussianTilt_eq_standardNormal _ _
    (lipschitzWith_one_gridValue t η (v :: levels)).continuous.measurable x]
  simp only [gridValue, Real.coe_toNNReal _ hStep]

private theorem gridValue_top_step (t : ℝ) (η : OrderParameter) (u : ℝ)
    (ht : 0 ≤ t) (hu : u ≤ 1) (hc : cumulative η u = 1) :
    gridValue t η [u, 1] = fun x => SpinGlass.BP.WIT.terminal x + t * (1 - u) / 2 := by
  have hStep : 0 ≤ t * (1 - u) := mul_nonneg ht (by linarith)
  have hterminal : gridValue t η [1] = SpinGlass.BP.WIT.terminal := by
    funext x
    rfl
  rw [gridValue_cons_cons t η u 1 [] hStep, hc,
    hterminal]
  funext x
  rw [SpinGlass.W.WIT002.scalarGaussianTilt_one_terminal,
    Real.coe_toNNReal _ hStep]

private theorem gridValue_left_step (t : ℝ) (q : Icc (0 : ℝ) 1) (s : ℝ) (ht : 0 ≤ t)
    (hsq : s < (q : ℝ)) :
    gridValue t (orderDirac q) [s, (q : ℝ), 1] =
      fun x => scalarGaussianHeat SpinGlass.BP.WIT.terminal (t * ((q : ℝ) - s)) x +
        t * (1 - (q : ℝ)) / 2 := by
  have hStep : 0 ≤ t * ((q : ℝ) - s) := mul_nonneg ht (sub_nonneg.mpr hsq.le)
  have hTop : cumulative (orderDirac q) (q : ℝ) = 1 := by
    rw [cumulative_orderDirac]
    simp
  have hLow : cumulative (orderDirac q) s = 0 := by
    rw [cumulative_orderDirac]
    simp [not_le_of_gt hsq]
  have hTopValue := gridValue_top_step t (orderDirac q) (q : ℝ) ht q.2.2 hTop
  calc
    gridValue t (orderDirac q) [s, (q : ℝ), 1] =
        scalarGaussianTilt (cumulative (orderDirac q) s)
          (Real.toNNReal (t * ((q : ℝ) - s)))
          (gridValue t (orderDirac q) [(q : ℝ), 1]) :=
      gridValue_cons_cons t (orderDirac q) s (q : ℝ) [1] hStep
    _ = scalarGaussianAverage (Real.toNNReal (t * (q - s)))
          (fun y => SpinGlass.BP.WIT.terminal y + t * (1 - (q : ℝ)) / 2) := by
      rw [hLow, hTopValue, SpinGlass.W.WIT002.scalarGaussianTilt_zeroMass]
    _ = fun x => scalarGaussianAverage (Real.toNNReal (t * ((q : ℝ) - s)))
          SpinGlass.BP.WIT.terminal x + t * (1 - (q : ℝ)) / 2 :=
      SpinGlass.W.WIT002.scalarGaussianAverage_add_const
        SpinGlass.W.WIT002.lipschitzWith_one_terminal _ _
    _ = fun x => scalarGaussianHeat SpinGlass.BP.WIT.terminal (t * ((q : ℝ) - s)) x +
          t * (1 - (q : ℝ)) / 2 := by
      funext x
      rw [scalarGaussianAverage_eq_standardNormal
        (Real.toNNReal (t * ((q : ℝ) - s)))
        SpinGlass.W.WIT002.lipschitzWith_one_terminal.continuous.measurable x]
      unfold scalarGaussianHeat
      rw [Real.coe_toNNReal _ hStep]

theorem main : SpinGlass.BP.CHEN.DiracCellPotentials := by
  intro t γ ht q hq
  constructor
  · intro s hs b x
    have hp := diracGridPotential_eq_gridValue t γ q s b x
    have hq0 : (0 : ℝ) < (q : ℝ) := hq.1
    have hq1 : (q : ℝ) < 1 := hq.2
    rcases hs.2.eq_or_lt with hEq | hLt
    · subst s
      have htail : [0, (q : ℝ), 1].filter (fun r => (q : ℝ) < r) = [1] := by
        have h0 : decide ((q : ℝ) < (0 : ℝ)) = false :=
          decide_eq_false (not_lt.mpr hq0.le)
        rw [List.filter_cons_of_neg (p := fun r : ℝ => decide ((q : ℝ) < r)) (by simp [h0]),
          List.filter_cons_of_neg (p := fun r : ℝ => decide ((q : ℝ) < r)) (by simp),
          List.filter_cons_of_pos (p := fun r : ℝ => decide ((q : ℝ) < r)) (by simpa using hq1)]
        simp
      rw [hp, htail]
      have hc : cumulative (orderDirac q) q = 1 := by
        rw [cumulative_orderDirac]
        simp
      have htop := gridValue_top_step t (orderDirac q) q ht.le (by linarith) hc
      simpa [scalarGaussianHeat_zero] using congrFun htop (x ())
    · have htail : [0, (q : ℝ), 1].filter (fun r => s < r) = [(q : ℝ), 1] := by
        have h0 : decide (s < (0 : ℝ)) = false := decide_eq_false (not_lt.mpr hs.1)
        have hq : decide (s < (q : ℝ)) = true := decide_eq_true hLt
        rw [List.filter_cons_of_neg (p := fun r : ℝ => decide (s < r)) (by simp [h0]),
          List.filter_cons_of_pos (p := fun r : ℝ => decide (s < r)) (by simp [hq]),
          List.filter_cons_of_pos (p := fun r : ℝ => decide (s < r))
            (by simpa using lt_trans hLt hq1)]
        simp
      rw [hp, htail]
      exact congrFun (gridValue_left_step t q s ht.le hLt) (x ())
  · intro s hs b x
    have hp := diracGridPotential_eq_gridValue t γ q s b x
    have hq0 : (0 : ℝ) < (q : ℝ) := hq.1
    have hq1 : (q : ℝ) < 1 := hq.2
    rcases hs.2.eq_or_lt with hEq | hLt
    · subst s
      have htail : [0, (q : ℝ), 1].filter (fun r => (1 : ℝ) < r) = [] := by
        have h0 : decide ((1 : ℝ) < (0 : ℝ)) = false :=
          decide_eq_false (by norm_num)
        have hq : decide ((1 : ℝ) < (q : ℝ)) = false :=
          decide_eq_false hq1.not_gt
        rw [List.filter_cons_of_neg (p := fun r : ℝ => decide ((1 : ℝ) < r)) (by simp [h0]),
          List.filter_cons_of_neg (p := fun r : ℝ => decide ((1 : ℝ) < r)) (by simp [hq]),
          List.filter_cons_of_neg (p := fun r : ℝ => decide ((1 : ℝ) < r)) (by simp)]
        simp
      rw [hp, htail]
      change SpinGlass.BP.WIT.terminal (x ()) =
        SpinGlass.BP.WIT.terminal (x ()) + t * (1 - 1) / 2
      simp
    · have htail : [0, (q : ℝ), 1].filter (fun r => s < r) = [1] := by
        have h0 : decide (s < (0 : ℝ)) = false :=
          decide_eq_false (not_lt.mpr (le_trans hq0.le hs.1))
        have hq : decide (s < (q : ℝ)) = false := decide_eq_false (not_lt.mpr hs.1)
        rw [List.filter_cons_of_neg (p := fun r : ℝ => decide (s < r)) (by simp [h0]),
          List.filter_cons_of_neg (p := fun r : ℝ => decide (s < r)) (by simp [hq]),
          List.filter_cons_of_pos (p := fun r : ℝ => decide (s < r)) (by simpa using hLt)]
        simp
      rw [hp, htail]
      have hc : cumulative (orderDirac q) s = 1 := by
        rw [cumulative_orderDirac]
        simp [hs.1]
      have htop := gridValue_top_step t (orderDirac q) s ht.le hLt.le hc
      exact congrFun htop (x ())

end

end SpinGlass.W.CHEN002
