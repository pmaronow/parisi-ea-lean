module
public import Parisi.OddExpansion.Statements.Budgets

namespace Parisi.OddExpansion.Proofs

open Parisi.Spatial

public theorem oeJoinExtra : Parisi.oeJoinExtraStatement := by
  unfold Parisi.oeJoinExtraStatement
  intro d L C a q E G N r m n v R b hR hE hG
  unfold Parisi.oeExtra at hE hG ⊢
  obtain ⟨hEc, hEs, hEm, hEV, hEw, hEK⟩ := hE
  obtain ⟨hGc, hGs, hGm, hGV, hGw, hGK⟩ := hG
  obtain ⟨hRc, hRs, hRf⟩ := hR
  obtain ⟨hRcMem, -, -, -⟩ := hRc
  obtain ⟨hRsMem, hRsMass, -, -⟩ := hRs
  obtain ⟨hFm, -, hFV⟩ := hRf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro z hz
    rcases hRcMem z hz with ⟨u, hu, hzu⟩ | ⟨u, hu, hzu⟩
    · rw [hzu]; exact hEc u hu
    · rw [hzu]; exact hGc u hu
  ·
    intro z hz
    rcases hRsMem z hz with ⟨u, hu, hzu⟩ | ⟨u, hu, hzu⟩
    · rw [hzu]; exact hEs u hu
    · rw [hzu]; exact hGs u hu
  ·
    have e : mass (Parisi.oeBlend a 1 E G).signals =
        |a| * mass E.signals + |(1:ℝ)| * mass G.signals := hRsMass
    rw [e, abs_one]
    have hA : |a| * mass E.signals ≤ |a| * (1 * wordCost C n m) :=
      mul_le_mul_of_nonneg_left hEm (abs_nonneg a)
    have key : (|a| + q) * wordCost C n m =
        |a| * (1 * wordCost C n m) + q * wordCost C n m := by ring
    rw [key]
    linarith
  ·
    exact hFV _ _ hEV hGV
  ·
    show max E.correction.width G.correction.width ≤ v + 6 * m
    exact max_le hEw hGw
  ·
    have e : (Parisi.oeBlend a 1 E G).correction.mass =
        |a| * E.correction.mass + |(1:ℝ)| * G.correction.mass := hFm
    rw [e, abs_one]
    have hA : |a| * E.correction.mass ≤
        |a| * (1 * ((v:ℝ) + (b:ℝ)) * wordCost C n m) :=
      mul_le_mul_of_nonneg_left hEK (abs_nonneg a)
    have key : (|a| + q) * ((v:ℝ) + (b:ℝ)) * wordCost C n m =
        |a| * (1 * ((v:ℝ) + (b:ℝ)) * wordCost C n m) +
          q * ((v:ℝ) + (b:ℝ)) * wordCost C n m := by ring
    rw [key]
    linarith

end Parisi.OddExpansion.Proofs
