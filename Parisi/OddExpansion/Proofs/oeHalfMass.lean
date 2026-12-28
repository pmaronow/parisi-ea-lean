module
public import Parisi.OddExpansion.Statements.Budgets

namespace Parisi.OddExpansion.Proofs

open Parisi Parisi.Spatial

private theorem abs_half_real : |(1/2 : ℝ)| = 1/2 := abs_of_pos (by norm_num)

public theorem oeHalfMass : Parisi.oeHalfMassStatement := by
  unfold Parisi.oeHalfMassStatement
  intro d L S T M r c m n v R hS hT hR
  unfold shortenOK at hS
  unfold taylorOK at hT
  unfold oeRules at hR
  obtain ⟨-, hSmass, hSch⟩ := hS
  obtain ⟨hTmass, -, hTch, -⟩ := hT
  obtain ⟨hl, -, -⟩ := hR
  obtain ⟨-, -, -, hfilt⟩ := hl

  have hG : mass ((oeMixList (1/2) (1/2) S.children T.children).filter
      (fun z => decide (len z.2.chain = len M.chain + 1))) =
      |(1/2:ℝ)| * mass (S.children.filter (fun z => decide (len z.2.chain = len M.chain + 1))) +
      |(1/2:ℝ)| * mass (T.children.filter (fun z => decide (len z.2.chain = len M.chain + 1))) :=
    hfilt (fun N => decide (len N.chain = len M.chain + 1))
  have hH : mass ((oeMixList (1/2) (1/2) S.children T.children).filter
      (fun z => decide (len z.2.chain < len M.chain))) =
      |(1/2:ℝ)| * mass (S.children.filter (fun z => decide (len z.2.chain < len M.chain))) +
      |(1/2:ℝ)| * mass (T.children.filter (fun z => decide (len z.2.chain < len M.chain))) :=
    hfilt (fun N => decide (len N.chain < len M.chain))

  have hSnil : S.children.filter (fun z => decide (len z.2.chain = len M.chain + 1)) = [] :=
    List.filter_eq_nil_iff.2 fun a ha => by
      have := (hSch a ha).2.1
      simp
      omega
  have hTself : T.children.filter (fun z => decide (len z.2.chain = len M.chain + 1)) =
      T.children :=
    List.filter_eq_self.2 fun a ha => by
      have := (hTch a ha).2.1
      simp [this]
  have hSself : S.children.filter (fun z => decide (len z.2.chain < len M.chain)) =
      S.children :=
    List.filter_eq_self.2 fun a ha => by
      have := (hSch a ha).2.1
      simp [this]
  have hTnil : T.children.filter (fun z => decide (len z.2.chain < len M.chain)) = [] :=
    List.filter_eq_nil_iff.2 fun a ha => by
      have := (hTch a ha).2.1
      simp
      omega
  have hmnil : mass ([] : List (ℝ × Node d L)) = 0 := by
    simp [mass]
  have hnn : 0 ≤ shortSize m v / (d.val : ℝ) := by
    unfold shortSize
    positivity
  constructor
  · show mass ((oeMixList (1/2) (1/2) S.children T.children).filter
        (fun z => decide (len z.2.chain = len M.chain + 1))) ≤ wordCost c n m
    rw [hG, hSnil, hTself, hmnil, abs_half_real]
    linarith
  · show mass ((oeMixList (1/2) (1/2) S.children T.children).filter
        (fun z => decide (len z.2.chain < len M.chain))) ≤ shortSize m v / d.val
    rw [hH, hSself, hTnil, hmnil, abs_half_real]
    linarith

end Parisi.OddExpansion.Proofs
