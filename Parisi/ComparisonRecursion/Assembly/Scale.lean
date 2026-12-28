module
public import Parisi.ComparisonRecursion.Statements.Scale

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

theorem crArithmetic_of_costs (ht : CRThresholdStatement) (hr : CRRangeStatement)
    (hs : CRSizeStatement) (hw : CRWordCostStatement) : CRArithmeticStatement := by
  intro p A K hK hk
  filter_upwards [ht A] with d hd
  intro m b n v R he
  obtain ⟨⟨_, hm, _, hx, hn, _⟩, _, hv, hR⟩ := he
  rw [Nat.cast_add, Nat.cast_one] at hx hR
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hr d m K hm (hd.2 m hm hx) hK
  obtain ⟨h₆, h₇, h₈⟩ := hs p A K m v R hk hm hv hR
  obtain ⟨h₉, h₁₀⟩ := hw p A K m n hk hm hn
  exact ⟨h₁, hd.1, h₂, h₃, h₄, h₅, h₆.trans h₅, h₇.trans h₅,
    h₈.trans h₅, h₉.trans h₅, h₁₀.trans (h₉.trans h₅)⟩

theorem crPrepare_of_inputs (hb : CRBaseStatement) (ha : CRArithmeticStatement)
    (hs : CRStepRegimeStatement) (hw : CRWideStatement) : CRPrepareStatement := by
  intro hpair hodd hmom hchain hscore hpins haux hgeo p
  obtain ⟨_, c, _, hc, _, hi⟩ := hodd p
  refine ⟨c, hc, ?_⟩
  intro A _hA
  obtain ⟨I, _, hI⟩ := hi (A+1) (Nat.succ_pos _)
  obtain ⟨P, _, hP⟩ := hpair p (crWide A c) (by unfold crWide; omega)
  obtain ⟨M, _, hM⟩ := hmom p
  obtain ⟨S, hS, hscore'⟩ := hscore.1 p.t p.ht
  obtain ⟨C, _, _, hpin⟩ := hpins p
  obtain ⟨T, _, hT⟩ := hpin (A+1) (Nat.succ_pos _)
  let K := max (max (max 1 (crFloor p A)) (max I P)) (max (max M S) T)
  have h₁ : max 1 (crFloor p A) ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : max I P ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : max M S ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : T ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK := (le_max_left _ _).trans h₁
  refine ⟨K, hK, ?_⟩
  filter_upwards [ha p A K hK ((le_max_right _ _).trans h₁), hI, hP, hM, hchain.2.1]
    with d hn it pa mo ch
  intro L
  exact ⟨hb haux p d L, hgeo, ch L, hc, hK, hn, hs d A, (fun m b n v R => hw d A c m b n v R hc),
    ⟨I, (le_max_left _ _).trans h₂, it L⟩,
    ⟨P, (le_max_right _ _).trans h₂, pa L⟩,
    ⟨M, (le_max_left _ _).trans h₃, mo L⟩,
    ⟨S, hS, (le_max_right _ _).trans h₃, hscore' p rfl d L⟩,
    ⟨C, T, h₄, hT d L⟩⟩

end Parisi
