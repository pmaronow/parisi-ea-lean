module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

private theorem psbs_abs_wsum_le {S : Type} [Fintype S] (c x : S → ℝ) (B : ℝ)
    (hc : ∀ h, 0 ≤ c h) (hx : ∀ h, |x h| ≤ B) :
    |∑ h, c h * x h| ≤ B * ∑ h, c h := by
  calc |∑ h, c h * x h| ≤ ∑ h, |c h * x h| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ h, c h * |x h| := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [abs_mul, abs_of_nonneg (hc h)]
    _ ≤ ∑ h, c h * B :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hx h) (hc h)
    _ = B * ∑ h, c h := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => mul_comm _ _

private theorem psbs_abs_row_le {I S : Type} [Fintype I] [Fintype S] (A : S → I → ℝ)
    (j : I) (h : S) : |A h j| ≤ ∑ h', |A h' j| :=
  Finset.single_le_sum (f := fun h' => |A h' j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ h)

private theorem psbs_sq_row_le {I S : Type} [Fintype I] [Fintype S] (A : S → I → ℝ)
    (j : I) (h : S) : |A h j ^ 2| ≤ ∑ h', A h' j ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun h' => A h' j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ h)

private theorem psbs_mean_le {I S : Type} [Fintype I] [Fintype S] (A : S → I → ℝ)
    (w : S → ℝ) (z : I → ℝ) (j : I) (hw : ∀ h, 0 ≤ w h) (hZ : 0 < Parisi.psZ A w z) :
    |Parisi.psMean A w z j| ≤ ∑ h, |A h j| := by
  have hraw : Parisi.psRaw A w z j 1
      = ∑ h, (w h * Real.exp (Parisi.Local.lin (A h) z)) * A h j := by
    unfold Parisi.psRaw
    simp only [pow_one]
  have hZ' : Parisi.psZ A w z = ∑ h, w h * Real.exp (Parisi.Local.lin (A h) z) := rfl
  have hc : ∀ h, 0 ≤ w h * Real.exp (Parisi.Local.lin (A h) z) :=
    fun h => mul_nonneg (hw h) (Real.exp_pos _).le
  have key : |∑ h, (w h * Real.exp (Parisi.Local.lin (A h) z)) * A h j|
      ≤ (∑ h, |A h j|) * ∑ h, w h * Real.exp (Parisi.Local.lin (A h) z) :=
    psbs_abs_wsum_le (fun h => w h * Real.exp (Parisi.Local.lin (A h) z)) (fun h => A h j)
      _ hc (fun h => psbs_abs_row_le A j h)
  rw [hZ'] at hZ
  unfold Parisi.psMean
  rw [hraw, hZ', abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  exact key

private theorem psbs_var_le {I S : Type} [Fintype I] [Fintype S] (A : S → I → ℝ)
    (w : S → ℝ) (z : I → ℝ) (j : I) (hw : ∀ h, 0 ≤ w h) (hZ : 0 < Parisi.psZ A w z) :
    |Parisi.psVar A w z j| ≤ (∑ h, A h j ^ 2) + (∑ h, |A h j|) ^ 2 := by
  have hZ' : Parisi.psZ A w z = ∑ h, w h * Real.exp (Parisi.Local.lin (A h) z) := rfl
  have hraw : Parisi.psRaw A w z j 2
      = ∑ h, (w h * Real.exp (Parisi.Local.lin (A h) z)) * A h j ^ 2 := rfl
  have hc : ∀ h, 0 ≤ w h * Real.exp (Parisi.Local.lin (A h) z) :=
    fun h => mul_nonneg (hw h) (Real.exp_pos _).le
  have key : |∑ h, (w h * Real.exp (Parisi.Local.lin (A h) z)) * A h j ^ 2|
      ≤ (∑ h, A h j ^ 2) * ∑ h, w h * Real.exp (Parisi.Local.lin (A h) z) :=
    psbs_abs_wsum_le (fun h => w h * Real.exp (Parisi.Local.lin (A h) z))
      (fun h => A h j ^ 2) _ hc (fun h => psbs_sq_row_le A j h)
  have hq : |Parisi.psRaw A w z j 2 / Parisi.psZ A w z| ≤ ∑ h, A h j ^ 2 := by
    have hZ2 := hZ
    rw [hZ'] at hZ2
    rw [hraw, hZ', abs_div, abs_of_pos hZ2, div_le_iff₀ hZ2]
    exact key
  have hm := psbs_mean_le A w z j hw hZ
  have hm2 : Parisi.psMean A w z j ^ 2 ≤ (∑ h, |A h j|) ^ 2 :=
    sq_le_sq' (abs_le.mp hm).1 (abs_le.mp hm).2
  have hX := abs_le.mp hq
  unfold Parisi.psVar
  rw [abs_le]
  constructor
  · linarith [hX.1, hm2, sq_nonneg (∑ h, |A h j|)]
  · linarith [hX.2, sq_nonneg (Parisi.psMean A w z j), sq_nonneg (∑ h, |A h j|)]

private theorem psbs_mul_bound (a m B : ℝ) (h : |m| ≤ B) : |a * m| ≤ |a| * B := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg a)

private theorem psbs_nonneg_of_base {S : Type} [Fintype S] (w : S → ℝ) (hw : Parisi.psBase w) :
    ∀ h, 0 ≤ w h := by
  unfold Parisi.psBase at hw
  exact hw.1

private theorem psbs_gh_le {I S : Type} [Fintype I] [Fintype S] (P : Parisi.PsBlock I S)
    (hw : ∀ h, 0 ≤ P.w h) (hv : ∀ h, 0 ≤ P.v h) (z : I → ℝ) (j : I)
    (hZw : 0 < Parisi.psZ P.A P.w z) (hZv : 0 < Parisi.psZ P.A P.v z) :
    |P.g z j| + |P.h z j| ≤ |P.u j| + (|P.a| + |P.b|) *
      ((∑ h, |P.A h j|) + ((∑ h, P.A h j ^ 2) + (∑ h, |P.A h j|) ^ 2)) := by
  have hmw := psbs_mean_le P.A P.w z j hw hZw
  have hmv := psbs_mean_le P.A P.v z j hv hZv
  have hvw := psbs_var_le P.A P.w z j hw hZw
  have hvv := psbs_var_le P.A P.v z j hv hZv
  have ha1 := abs_le.mp (psbs_mul_bound P.a _ _ hmw)
  have hb1 := abs_le.mp (psbs_mul_bound P.b _ _ hmv)
  have ha2 := abs_le.mp (psbs_mul_bound P.a _ _ hvw)
  have hb2 := abs_le.mp (psbs_mul_bound P.b _ _ hvv)
  have hu1 : P.u j ≤ |P.u j| := le_abs_self _
  have hu2 : -|P.u j| ≤ P.u j := neg_abs_le _
  have hg : |P.g z j| ≤ |P.u j| + |P.a| * (∑ h, |P.A h j|) + |P.b| * (∑ h, |P.A h j|) := by
    unfold Parisi.PsBlock.g
    rw [abs_le]
    constructor
    · linarith [ha1.1, hb1.1]
    · linarith [ha1.2, hb1.2]
  have hh : |P.h z j| ≤ |P.a| * ((∑ h, P.A h j ^ 2) + (∑ h, |P.A h j|) ^ 2)
      + |P.b| * ((∑ h, P.A h j ^ 2) + (∑ h, |P.A h j|) ^ 2) := by
    unfold Parisi.PsBlock.h
    rw [abs_le]
    constructor
    · linarith [ha2.1, hb2.1]
    · linarith [ha2.2, hb2.2]
  linarith [hg, hh]

private theorem psbs_G_nonneg {I S : Type} [Fintype I] [Fintype S] (P : Parisi.PsBlock I S)
    (j : I) : 0 ≤ |P.u j| + (|P.a| + |P.b|) *
      ((∑ h, |P.A h j|) + ((∑ h, P.A h j ^ 2) + (∑ h, |P.A h j|) ^ 2)) := by
  positivity

private theorem psbs_gh_le_sum {I S : Type} [Fintype I] [Fintype S] (P : Parisi.PsBlock I S)
    (hw : ∀ h, 0 ≤ P.w h) (hv : ∀ h, 0 ≤ P.v h) (z : I → ℝ) (j : I)
    (hZw : 0 < Parisi.psZ P.A P.w z) (hZv : 0 < Parisi.psZ P.A P.v z) :
    |P.g z j| + |P.h z j| ≤ ∑ j', (|P.u j'| + (|P.a| + |P.b|) *
      ((∑ h, |P.A h j'|) + ((∑ h, P.A h j' ^ 2) + (∑ h, |P.A h j'|) ^ 2))) :=
  (psbs_gh_le P hw hv z j hZw hZv).trans
    (Finset.single_le_sum (f := fun j' => |P.u j'| + (|P.a| + |P.b|) *
      ((∑ h, |P.A h j'|) + ((∑ h, P.A h j' ^ 2) + (∑ h, |P.A h j'|) ^ 2)))
      (fun j' _ => psbs_G_nonneg P j') (Finset.mem_univ j))

private theorem psbs_abs_lin_le {I : Type} [Fintype I] (u z : I → ℝ) :
    |Parisi.Local.lin u z| ≤ (∑ j, |u j|) * (1 + ∑ j, |z j|) := by
  unfold Parisi.Local.lin
  calc |∑ j, u j * z j| ≤ ∑ j, |u j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |u j| * (1 + ∑ k, |z k|) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : |z j| ≤ ∑ k, |z k| :=
          Finset.single_le_sum (f := fun k => |z k|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)
        have h2 : 0 ≤ ∑ k, |z k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
    _ = (∑ j, |u j|) * (1 + ∑ k, |z k|) := by rw [Finset.sum_mul]

private theorem psbs_f_le {I S : Type} [Fintype I] [Fintype S] (P : Parisi.PsBlock I S)
    (z : I → ℝ) (K1 K2 : ℝ)
    (hK1 : |Real.log (Parisi.psZ P.A P.w z)| ≤ K1 * (1 + ∑ j, |z j|))
    (hK2 : |Real.log (Parisi.psZ P.A P.v z)| ≤ K2 * (1 + ∑ j, |z j|)) :
    P.f z ≤ Real.exp (((∑ j, |P.u j|) + |P.a| * K1 + |P.b| * K2) * (1 + ∑ j, |z j|)) := by
  unfold Parisi.PsBlock.f
  apply Real.exp_le_exp.mpr
  have hL := abs_le.mp (psbs_abs_lin_le P.u z)
  have hA : |P.a * Real.log (Parisi.psZ P.A P.w z)| ≤ |P.a| * (K1 * (1 + ∑ j, |z j|)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hK1 (abs_nonneg _)
  have hB : |P.b * Real.log (Parisi.psZ P.A P.v z)| ≤ |P.b| * (K2 * (1 + ∑ j, |z j|)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hK2 (abs_nonneg _)
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  linarith [hL.2, hA'.2, hB'.2]

public theorem PsBlockSize : Parisi.PsBlockSizeStatement := by
  unfold Parisi.PsBlockSizeStatement
  intro hZ hLog _hMom I S _ _ P hP
  have hv : Parisi.psBase P.w ∧ Parisi.psBase P.v := hP
  have hw0 := psbs_nonneg_of_base P.w hv.1
  have hv0 := psbs_nonneg_of_base P.v hv.2
  obtain ⟨K1, hK1, hK1b⟩ := hLog hZ I S P.A P.w hv.1
  obtain ⟨K2, hK2, hK2b⟩ := hLog hZ I S P.A P.v hv.2
  have hZw : ∀ z, 0 < Parisi.psZ P.A P.w z := hZ I S P.A P.w hv.1
  have hZv : ∀ z, 0 < Parisi.psZ P.A P.v z := hZ I S P.A P.v hv.2
  have hGsum0 : 0 ≤ ∑ j, (|P.u j| + (|P.a| + |P.b|) *
      ((∑ h, |P.A h j|) + ((∑ h, P.A h j ^ 2) + (∑ h, |P.A h j|) ^ 2))) :=
    Finset.sum_nonneg fun j _ => psbs_G_nonneg P j
  have hC0 : 0 ≤ (∑ j, |P.u j|) + |P.a| * K1 + |P.b| * K2 := by
    have h1 : 0 ≤ ∑ j, |P.u j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 := mul_nonneg (abs_nonneg P.a) hK1.le
    have h3 := mul_nonneg (abs_nonneg P.b) hK2.le
    linarith
  refine ⟨1 + ((∑ j, |P.u j|) + |P.a| * K1 + |P.b| * K2) + ∑ j, (|P.u j| + (|P.a| + |P.b|) *
      ((∑ h, |P.A h j|) + ((∑ h, P.A h j ^ 2) + (∑ h, |P.A h j|) ^ 2))), by linarith, ?_⟩
  intro z
  have hKC : (∑ j, |P.u j|) + |P.a| * K1 + |P.b| * K2 ≤
      1 + ((∑ j, |P.u j|) + |P.a| * K1 + |P.b| * K2) + ∑ j, (|P.u j| + (|P.a| + |P.b|) *
        ((∑ h, |P.A h j|) + ((∑ h, P.A h j ^ 2) + (∑ h, |P.A h j|) ^ 2))) := by
    linarith
  refine ⟨?_, fun j => ?_⟩
  · unfold Parisi.Local.envelope
    exact (psbs_f_le P z K1 K2 (hK1b z) (hK2b z)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKC (by positivity)))
  · exact (psbs_gh_le_sum P hw0 hv0 z j (hZw z) (hZv z)).trans (by linarith)

end Parisi.PinSeries.Proofs
