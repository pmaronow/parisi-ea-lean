module

public import Parisi.LocalChain.Statements.Odd
import Mathlib.Tactic.Abel

public section
namespace Parisi
open Spatial

theorem LCOddSmall_of_terms (orbit : LCOddOrbitStatement) (term : LCOddTermStatement)
    (hev : LCOddEvalStatement) : LCOddSmallStatement := by
  intro d L n R w a r b P ha hr hP
  obtain ⟨hDP, hQ⟩ := orbit r b P hP
  have hDQ := (orbit r b (LCOddB r b ∘ P) hQ).1
  refine ⟨?_, (hev a r P (LCOddB r b ∘ P)).1.le⟩
  intro t ht
  simp only [LCOddUnit, LCOddQuartet, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact term n R w a r P (1/4) ha hr hP
  · exact term n R w a r _ (-1/4) ha hr hQ
  · exact term n R w a r _ (-1/4) ha hr hDP
  · exact term n R w a r _ (1/4) ha hr hDQ

theorem LCOddParity_of_actions (hev : LCOddEvalStatement) (hm : LCOddMoveStatement)
    (flipV : LCOddFlipStatement) (swapV : LCOddSwapStatement) : LCOddParityStatement := by
  intro d L a r b P
  let Q := LCOddB r b ∘ P
  have val := (hev a r P Q).2
  constructor
  · intro σ y
    change (LCOddQuartet a r P Q).value (flipped σ (y+y+r)) y =
      -(LCOddQuartet a r P Q).value σ y
    rw [val, val, (hm r b y σ).1]
    exact flipV a r P Q (move σ y)
  · intro y σ
    change (LCOddQuartet a r P Q).value
      (fun i => σ i ∘ Equiv.swap (y+b) (y+b+LCOddS r b)) y =
      -(LCOddQuartet a r P Q).value σ y
    rw [val, val, (hm r b y σ).2]
    exact swapV a r b P (move σ y)

theorem LCOddPiece_of_small_parity (hs : LCOddSmallStatement) (hp : LCOddParityStatement)
    (distance : LCOddDistanceStatement) (geo : Contracts.GeometryStatement) :
    LCOddPieceStatement := by
  intro d L n R w a r b P ha hr hb hne hP
  have hbR := ha.2.2.2 b hb
  have hD : ∀ z ∈ a.offsets, radius (LCOddD r z) ≤ 2*R := by
    intro z hz
    exact (distance geo r z).trans ((Nat.add_le_add hr (ha.2.2.2 z hz)).trans
      (two_mul R).symm.le)
  have hS : radius (LCOddS r b) ≤ 3*R := by
    apply (distance geo (LCOddD r b) b).trans
    have := hD b hb
    omega
  refine ⟨sub_ne_zero.mpr hne, ?_, hbR, hS, hs n R w a r b P ha hD hP, ha.2.2.1, hp a r b P⟩
  change b + b + (r - b - b) = r
  abel

theorem LCOddStage_of_piece (piece : LCOddPieceStatement) (skip : LCOddSkipStatement)
    (nextP : LCOddNextStatement) (hev : LCOddEvalStatement) (deltaV : LCOddDeltaStatement)
    (grow : LCOddGrowStatement) : LCOddStageStatement := by
  intro d L n R w a r b U ha hr hb hnew hrep
  apply grow n R w a r b U hnew hrep
  by_cases hold : LCOddD r b = b ∨ LCOddD r b ∈ U
  · left
    funext σ y
    unfold LCOddPart
    rw [skip r b U hold]
  · have hP : LCOddWithin r (LCOddP r U) := by
      intro z
      unfold LCOddP
      split <;> simp
    have hnext := nextP r b U hnew (fun h => hold (Or.inr h))
    refine Or.inr ⟨LCOddUnit a r b (LCOddP r U),
      piece n R w a r b _ ha hr hb (fun h => hold (Or.inl h)) hP, ?_⟩
    intro σ y
    unfold LCOddUnit
    rw [(hev a r (LCOddP r U) (LCOddB r b ∘ LCOddP r U)).2]
    exact deltaV a r b U hnext σ y

theorem LCOddAtom_of_stage (stage : LCOddStageStatement) (full : LCOddFullStatement)
    (hm : LCOddMoveStatement) : LCOddAtomStatement := by
  intro d L n R w a r ha hr
  rw [← full n a r ha.2.1 (fun σ y => (hm r r y σ).1)]
  refine Finset.induction_on' (motive := fun U =>
    LCOddRep n R w r (|a.scalar| * U.card) (LCOddPart a r U)) a.offsets ?_ ?_
  · refine ⟨[], by simp [mass], ?_, by simp⟩
    have hP : LCOddP r ∅ = id := by funext z; simp [LCOddP]
    intro σ y
    simp [LCOddPart, hP, LCOddValue, evalList]
  · intro b U hb _ hnew ih
    exact stage n R w a r b U ha hr hb hnew ih

theorem LCOddForm_of_atom (atom : LCOddAtomStatement) (collect : LCOddCollectStatement) :
    LCOddFormStatement := by
  intro d L n R ψ r hψ hr
  exact collect n R ψ r fun a ha => atom n R ψ.width a r (hψ a ha) hr

theorem LCOdd_of_form (form : LCOddFormStatement) (cost : LCOddCostStatement)
    (finish : LCOddFinishStatement) : LCOddStatement := by
  intro d L n R r ψ _ hr hψ hodd
  exact finish n R ψ r hψ.2 hodd (cost ψ (fun a ha => (hψ.1 a ha).2.2.1))
    (form n R ψ r hψ.1 hr)

theorem LCOdd_of_leaves (h : LCOddLeavesStatement) (geo : Contracts.GeometryStatement) :
    ∀ (d : Dim) (L : Side), decomposeOdd d L := by
  obtain ⟨distance, skip, nextP, orbit, term, hev, hm, flipV, swapV, deltaV, grow,
    full, cost, collect, finish⟩ := h
  have hs : LCOddSmallStatement := LCOddSmall_of_terms orbit term hev
  have hp : LCOddParityStatement := LCOddParity_of_actions hev hm flipV swapV
  have piece : LCOddPieceStatement := LCOddPiece_of_small_parity hs hp distance geo
  have stage : LCOddStageStatement := LCOddStage_of_piece piece skip nextP hev deltaV grow
  have atom : LCOddAtomStatement := LCOddAtom_of_stage stage full hm
  exact LCOdd_of_form (LCOddForm_of_atom atom collect) cost finish

end Parisi
