module
public import Parisi.GuerraFinite.Statements.Bonds

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

private lemma logSum_lower {I : Type} [Fintype I] [Nonempty I] (x : I → ℝ) :
    -(∑ j, |x j|) ≤ Real.log (∑ i, Real.exp (x i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hpos : ∀ i, 0 < Real.exp (x i) := fun i => Real.exp_pos (x i)
  have hle : Real.exp (x i₀) ≤ ∑ i, Real.exp (x i) :=
    Finset.single_le_sum (f := fun i => Real.exp (x i)) (fun i _ => (hpos i).le)
      (Finset.mem_univ i₀)
  have hSpos : 0 < ∑ i, Real.exp (x i) := lt_of_lt_of_le (hpos i₀) hle
  have h1 : Real.log (Real.exp (x i₀)) ≤ Real.log (∑ i, Real.exp (x i)) :=
    Real.log_le_log (hpos i₀) hle
  rw [Real.log_exp] at h1
  have h2 : |x i₀| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
      (Finset.mem_univ i₀)
  have h3 : -|x i₀| ≤ x i₀ := neg_abs_le (x i₀)
  linarith

private lemma logSum_upper {I : Type} [Fintype I] [Nonempty I] (x : I → ℝ) :
    Real.log (∑ i, Real.exp (x i)) ≤ Real.log ((Fintype.card I : ℕ) : ℝ) + ∑ j, |x j| := by
  have hcard : (0 : ℝ) < ((Fintype.card I : ℕ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i, Real.exp (x i) ≤ Real.exp (∑ j, |x j|) := by
    intro i
    refine Real.exp_le_exp.mpr ((le_abs_self (x i)).trans ?_)
    exact Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
      (Finset.mem_univ i)
  have hsum : ∑ i, Real.exp (x i) ≤ ((Fintype.card I : ℕ) : ℝ) * Real.exp (∑ j, |x j|) := by
    calc ∑ i, Real.exp (x i)
        ≤ ∑ _i : I, Real.exp (∑ j, |x j|) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = ((Fintype.card I : ℕ) : ℝ) * Real.exp (∑ j, |x j|) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : 0 < ∑ i, Real.exp (x i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos (x i)) Finset.univ_nonempty
  have hlog := Real.log_le_log hpos hsum
  rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  exact hlog

private lemma logSum_bound {I : Type} [Fintype I] [Nonempty I] (x : I → ℝ) :
    |Real.log (∑ i, Real.exp (x i))| ≤
      (∑ j, |x j|) + |Real.log ((Fintype.card I : ℕ) : ℝ)| := by
  have h1 := logSum_lower x
  have h2 := logSum_upper x
  have h3 := abs_nonneg (Real.log ((Fintype.card I : ℕ) : ℝ))
  have h4 := le_abs_self (Real.log ((Fintype.card I : ℕ) : ℝ))
  rw [abs_le]
  constructor
  · linarith
  · linarith

public theorem GFLogSumInt : Parisi.GFLogSumIntStatement := by
  unfold Parisi.GFLogSumIntStatement
  intro Ω I _ _ _ μ _ E hE
  have hAbs : Integrable (fun ω => ∑ j, |E ω j|) μ :=
    integrable_finsetSum Finset.univ (fun j _ => (hE j).abs)
  have hS : AEStronglyMeasurable (fun ω => ∑ i, Real.exp (E ω i)) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ
      (fun i _ => Real.continuous_exp.comp_aestronglyMeasurable (hE i).aestronglyMeasurable)
  have hL : AEStronglyMeasurable (fun ω => Real.log (∑ i, Real.exp (E ω i))) μ :=
    (Real.measurable_log.comp_aemeasurable hS.aemeasurable).aestronglyMeasurable
  refine Integrable.mono' (hAbs.add (integrable_const (|Real.log ((Fintype.card I : ℕ) : ℝ)|)))
    hL ?_
  exact ae_of_all μ (fun ω => by
    rw [Real.norm_eq_abs]
    exact logSum_bound (fun i => E ω i))

end Parisi.GuerraFinite.Proofs
