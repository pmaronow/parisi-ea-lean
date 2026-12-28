module
public import Parisi.RetentionIdentity.Statements.Addition

namespace Parisi.RetentionIdentity.Proofs

private theorem riMark_eq_omit_of_mem {V : Type} [Fintype V] [DecidableEq V]
    (a : ℝ) (ha : 0 < a) (i : V) (s : Finset V) (hs : i ∈ s)
    (h : Local.bernoulliMass a s = a * Parisi.riOmit a i s) :
    Parisi.riMark a i s = Parisi.riOmit a i s := by
  unfold Parisi.riMark Parisi.riBit
  simp only [hs, ↓reduceIte]
  rw [h, mul_one]
  exact mul_div_cancel_left₀ _ ha.ne'

private theorem riMark_erase_self {V : Type} [Fintype V] [DecidableEq V]
    (a : ℝ) (i : V) (s : Finset V) :
    Parisi.riMark a i (s.erase i) = 0 := by
  unfold Parisi.riMark Parisi.riBit
  have hn : i ∉ s.erase i := Finset.notMem_erase i s
  simp only [hn, ↓reduceIte, mul_zero, zero_div]

public theorem riSignedPairStep : Parisi.riSignedPairStepStatement := by
  unfold Parisi.riSignedPairStepStatement
  intro hPair hFac
  unfold Parisi.riPairSplitStatement at hPair
  unfold Parisi.riFactorsStatement at hFac
  unfold Parisi.riSignedPairStatement
  intro V iF iD a ha i f
  calc (∑ s : Finset V, Parisi.riOmit a i s * (if i ∈ s then 1 else -1) * f s)
      = ∑ s : Finset V, (if i ∈ s then
          Parisi.riOmit a i s * (if i ∈ s then 1 else -1) * f s +
            Parisi.riOmit a i (s.erase i) * (if i ∈ s.erase i then 1 else -1) * f (s.erase i)
          else 0) :=
        hPair V i (fun s => Parisi.riOmit a i s * (if i ∈ s then 1 else -1) * f s)
    _ = ∑ s : Finset V, (if i ∈ s then
          Parisi.riMark a i s * (f s - f (s.erase i)) +
            Parisi.riMark a i (s.erase i) * (f (s.erase i) - f ((s.erase i).erase i))
          else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : i ∈ s
        · have hn : i ∉ s.erase i := Finset.notMem_erase i s
          have h1 : Parisi.riOmit a i (s.erase i) = Parisi.riOmit a i s := (hFac V a i s hs).1
          have h2 : Local.bernoulliMass a s = a * Parisi.riOmit a i s := (hFac V a i s hs).2.1
          have h3 := riMark_eq_omit_of_mem a ha i s hs h2
          simp only [hs, hn, ↓reduceIte, riMark_erase_self, h3, h1]
          ring
        · simp [hs]
    _ = ∑ s : Finset V, Parisi.riMark a i s * (f s - f (s.erase i)) :=
        (hPair V i (fun s => Parisi.riMark a i s * (f s - f (s.erase i)))).symm

end Parisi.RetentionIdentity.Proofs
