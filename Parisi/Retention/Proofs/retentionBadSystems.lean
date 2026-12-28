module
public import Parisi.Retention.Statements.Growth
public import Mathlib.Analysis.SpecificLimits.Basic

namespace Parisi.Retention.Proofs

open Filter Topology
open Parisi Parisi.Local

theorem defect_nonneg_retention {V : Type} [Fintype V] (K : Profile V) : 0 ≤ defect K := by
  unfold defect mean
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem thin_nonneg_retention {V : Type} [Fintype V] (K : Profile V) : 0 ≤ thin K := by
  unfold thin mean rowSq
  exact div_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (Nat.cast_nonneg _)

public theorem retentionBadSystems : Parisi.retentionBadSystemsStatement := by
  intro p C ε H
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose D hD using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (hpos n)
  have hbound : ∀ n : ℕ, defect (D n).K ≤ 1 / ((n : ℝ) + 1) ∧
      thin (D n).K ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hsum := (hD n).2.1
    have hd := defect_nonneg_retention (D n).K
    have ht := thin_nonneg_retention (D n).K
    exact ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdef : Tendsto (fun n => defect (D n).K) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => defect_nonneg_retention (D n).K) (fun n => (hbound n).1)
  have hthin : Tendsto (fun n => thin (D n).K) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => thin_nonneg_retention (D n).K) (fun n => (hbound n).2)
  exact ⟨D, fun n i => (hD n).1 i, hdef, hthin, fun n => (hD n).2.2⟩

end Parisi.Retention.Proofs
