module
public import Parisi.PinProducts.Statements.Edges

public section
noncomputable section
open scoped Classical
namespace Parisi
open Spatial PP.E

theorem PPESupport_of_count (hI : PPEIncidentStatement) (hCard : PPEInnerCardStatement)
    (hCount : PPECountStatement) : PPESupportStatement := by
  intro d L B k S T m hsub hm
  refine ⟨?_, hCount d L B k S T m hsub (hCard d L (PP.total S))⟩
  intro c hc
  have h : ∀ x ∈ PP.total S, ∀ y, ¬ Link c x y :=
    fun x hx y hxy => hc (((hI d L).2 B c).mpr ⟨x, hsub hx, y, hxy⟩)
  have hinner : ¬ Inner (PP.total S) c := by
    rintro ⟨x, hx, y, _, hxy⟩
    exact h x hx y hxy
  have hu : c ∉ Finset.univ.image m := by
    intro he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨x, hx, hxy⟩ := hm a
    exact h x (Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ _, hx⟩) _ hxy
  rw [selector, ite_eq_right hinner, ite_eq_right hu]

theorem PPEInside_of_slope (hI : PPEIncidentStatement) (hE : PPEEndpointsStatement)
    (hSlope : PPEInsideSlopeStatement) (hR : PPEResponsesStatement) : PPEInsideStatement := by
  intro p d L B k S T m hsub j D hD σ c x y hxy hx hy
  have hc : c ∈ incident B := ((hI d L).2 B c).mpr ⟨x, hsub hx, y, hxy⟩
  have hin : Inner (PP.total S) c := ⟨x, hx, y, hy, hxy⟩
  obtain ⟨hi, hf⟩ := hE d L c x y hxy
  have hs : (∃ i, Inner (S i) c) ↔ Together S x y := exists_congr fun i => hi (S i)
  have hd := hSlope d L B j D σ c x y ⟨hD.1, hD.2.1, rfl⟩
    (by rw [hD.2.2]; exact hsub) (by rw [hD.2.2]; exact hx) (by rw [hD.2.2]; exact hy) hc hf
  obtain ⟨h10, h14, h00, h04, _⟩ := hR p d
  rw [selector, ite_eq_left hin, hd]
  by_cases hS : Together S x y
  · rw [ite_eq_left (hs.mpr hS)]
    by_cases ht : Together D x y
    · rw [ite_eq_left ht, h10, ite_eq_left (show Together S x y ↔ Together D x y from
        ⟨fun _ => ht, fun _ => hS⟩)]
    · have hne : ¬ (Together S x y ↔ Together D x y) := fun h => ht (h.mp hS)
      rw [ite_eq_right ht, h14, ite_eq_right hne]
  · rw [ite_eq_right (mt hs.mp hS)]
    by_cases ht : Together D x y
    · have hne : ¬ (Together S x y ↔ Together D x y) := fun h => hS (h.mpr ht)
      rw [ite_eq_left ht, h00, ite_eq_right hne]
    · rw [ite_eq_right ht, h04, ite_eq_left (show Together S x y ↔ Together D x y from
        ⟨fun h => (hS h).elim, fun h => (ht h).elim⟩)]

theorem PPEKill_of_inside (hI : PPEIncidentStatement) (hIn : PPEInsideStatement)
    (hSplit : PPENoSplitStatement) (hMerge : PPENoMergeStatement) : PPEKillStatement := by
  intro p d L B k S T m hB hsub j D hD hbad σ
  by_contra hn
  apply hbad
  have ha : Agree S D := by
    intro x hx y hy hxy
    obtain ⟨c, hc⟩ := (hI d L).1 x y hxy
    by_contra hne
    apply hn
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    rw [hIn p d L B k S T m hsub j D hD σ c x y hc hx hy, ite_eq_right hne]
  exact hMerge d L B k S T hB j D hD ha (hSplit d L B k S T hB j D hD ha)

theorem PPEUnmarked_of_slopes (hI : PPEIncidentStatement) (hE : PPEEndpointsStatement)
    (hIn : PPEInsideStatement) (hBoundary : PPEBoundarySlopeStatement)
    (hAway : PPEAwaySlopeStatement) (hR : PPEResponsesStatement) : PPEUnmarkedStatement := by
  intro p d L B k S T m hS hsub σ c hu
  by_cases hin : Inner (PP.total S) c
  · obtain ⟨x, hx, y, hy, hxy⟩ := hin
    have h : Inner (PP.total S) c := ⟨x, hx, y, hy, hxy⟩
    have hn : ¬ (c ∈ incident (PP.total S) ∧ ¬ Inner (PP.total S) c) :=
      fun hb => hb.2 h
    rw [hIn p d L B k S T m hsub k S hS σ c x y hxy hx hy, ite_eq_left Iff.rfl,
      boundaryFactor, ite_eq_right hn]
  rw [selector, ite_eq_right hin, ite_eq_right hu]
  obtain ⟨_, _, _, _, h0, hr⟩ := hR p d
  by_cases hc : c ∈ incident (PP.total S)
  · obtain ⟨x, hx, y, hxy⟩ := ((hI d L).2 _ c).mp hc
    have hy : y ∉ PP.total S := fun h => hin ⟨x, hx, y, h, hxy⟩
    have hb := ((hI d L).2 B c).mpr ⟨x, hsub hx, y, hxy⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    rw [hBoundary d L B k S σ c x y i hS hsub hi hy hb (hE d L c x y hxy).2,
      boundaryFactor, ite_eq_left (And.intro hc hin)]
    exact (hr _).1
  · have hn : ¬ (c ∈ incident (PP.total S) ∧ ¬ Inner (PP.total S) c) :=
      fun h => hc h.1
    rw [hAway d L B k S σ c hc, h0, boundaryFactor, ite_eq_right hn]

theorem PPEMarked_of_slope (hI : PPEIncidentStatement) (hE : PPEEndpointsStatement)
    (hBoundary : PPEBoundarySlopeStatement) (hR : PPEResponsesStatement) : PPEMarkedStatement := by
  intro p d L B k S T m hB hS hsub hm σ a
  obtain ⟨x, hx, hxy⟩ := hm a
  have hxU : x ∈ PP.total S := Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ _, hx⟩
  have hy : a.2.val ∉ B := Finset.disjoint_left.mp (hB.1 a.1).2.2.1 a.2.property
  have hyU : a.2.val ∉ PP.total S := fun h => hy (hsub h)
  obtain ⟨hi, hf⟩ := hE d L (m a) x a.2.val hxy
  have hn : ¬ Inner (PP.total S) (m a) := fun h => hyU ((hi _).mp h).2
  have hc := ((hI d L).2 (PP.total S) (m a)).mpr ⟨x, hxU, _, hxy⟩
  have hb := ((hI d L).2 B (m a)).mpr ⟨x, hsub hxU, _, hxy⟩
  have ha : m a ∈ Finset.univ.image m := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hforce : PP.force B ∅ (σ a.1) a.2.val = σ a.1 a.2.val := by
    simp only [PP.force, ite_eq_right hy]
  obtain ⟨_, _, _, _, _, hr⟩ := hR p d
  rw [selector, ite_eq_right hn, ite_eq_left ha, hBoundary d L B k S σ _ x _ a.1 hS hsub hx hyU hb hf,
    boundaryFactor, ite_eq_left (And.intro hc hn), hforce]
  exact (hr _).2

theorem PPEPrescribed_of_marks (hU : PPEUnmarkedStatement) (hM : PPEMarkedStatement)
    (hX : PPEExtractStatement) : PPEPrescribedStatement := by
  intro p d L B k S T m hB hsub hm hinj
  have hS : PP.Cover (PP.total S) S :=
    ⟨fun i => (hB.1 i).2.1.1, fun i j h => (hB.2 i j h).1, rfl⟩
  refine ⟨∏ c, boundaryFactor p (PP.total S) c, ?_, ?_⟩
  · apply Finset.one_le_prod₀
    intro c _
    unfold boundaryFactor
    split
    · apply Real.one_le_exp_iff.mpr
      exact mul_nonneg (by norm_num) (div_nonneg p.ht.le
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
    · exact le_rfl
  · intro σ
    exact hX d L k T m σ (fun c => PP.response p d (selector S T m c) (PP.slope B S σ c))
      (boundaryFactor p (PP.total S)) hinj (hU p d L B k S T m hS hsub σ)
      (hM p d L B k S T m hB hS hsub hm σ)

theorem PPESelect_of_prescribed (hI : PPEIncidentStatement) (hMarks : PPEMarksStatement)
    (hSup : PPESupportStatement) (hKill : PPEKillStatement)
    (hGood : PPEPrescribedStatement) : PPESelectStatement := by
  intro p d L B k S T hB
  have hsub : PP.total S ⊆ B := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (hB.1 i).1 hi
  obtain ⟨m, hm, hinj⟩ := hMarks d L B k S T hB (hI d L).1
  obtain ⟨hu, hc⟩ := hSup d L B k S T m hsub hm
  obtain ⟨R, hr, hg⟩ := hGood p d L B k S T m hB hsub hm hinj
  exact ⟨selector S T m, R, hu, hc, hr, hKill p d L B k S T m hB hsub, hg⟩

theorem PPESelect_of_leaves (hI : PPEIncidentStatement) (hE : PPEEndpointsStatement)
    (hCard : PPEInnerCardStatement) (hMarks : PPEMarksStatement) (hCount : PPECountStatement)
    (hSplit : PPENoSplitStatement) (hMerge : PPENoMergeStatement)
    (hSlope : PPEInsideSlopeStatement) (hBoundary : PPEBoundarySlopeStatement)
    (hAway : PPEAwaySlopeStatement) (hR : PPEResponsesStatement)
    (hX : PPEExtractStatement) : PPESelectStatement := by
  have hIn := PPEInside_of_slope hI hE hSlope hR
  exact PPESelect_of_prescribed hI hMarks (PPESupport_of_count hI hCard hCount)
    (PPEKill_of_inside hI hIn hSplit hMerge)
    (PPEPrescribed_of_marks (PPEUnmarked_of_slopes hI hE hIn hBoundary hAway hR)
      (PPEMarked_of_slope hI hE hBoundary hR) hX)

end Parisi
