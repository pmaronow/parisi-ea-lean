module
public import Parisi.OddExpansion.Statements.Sums
import Mathlib.Tactic.Positivity

public section
namespace Parisi
open Spatial

theorem oeFreeSum_of_fold (hfold : oeFoldStatement) (hem : oeEmptyStatement)
    (hr : oeRulesStatement) (hj : oeJoinPackStatement) (hl : oeRegularLinearStatement) :
    oeFreeSumStatement := by
  intro p d L C N r m n v R l hone
  let Y := System × {F : Field d L // FieldFirst n F}
  have h0 := hem d L C N r m n v R 0
  have h := hfold d L Y l (fun q E => oePack C q E N r m n v R)
    (fun u y => (oeNode N u).eval p y.1 y.2.val)
    (fun E y => E.regular p y.1 y.2.val)
    (fun y => oeFreeRate p C y.1 y.2.val (len N.chain) m n v R)
    h0.1 (fun y => h0.2.2.1 p y.1 y.2.val)
  have hjoin : ∀ (a q : ℝ) (E G : Expansion d L), oePack C 1 E N r m n v R →
      oePack C q G N r m n v R → oePack C (|a|+q) (oeBlend a 1 E G) N r m n v R ∧
      ∀ y : Y, (oeBlend a 1 E G).regular p y.1 y.2.val =
        a * E.regular p y.1 y.2.val + G.regular p y.1 y.2.val := by
    intro a q E G hE hG
    refine ⟨hj d L C a q E G N r m n v R (hr d L a 1 E G) hE hG, ?_⟩
    intro y
    rw [hl, one_mul]
  have hEach := fun z hz => (hone z hz).elim (fun E hE =>
    show ∃ G, oePack C 1 G N r m n v R ∧ ∀ y : Y,
      |(oeNode N z.2).eval p y.1 y.2.val - G.regular p y.1 y.2.val| ≤
        oeFreeRate p C y.1 y.2.val (len N.chain) m n v R from
      ⟨E, hE.1, fun y => hE.2 y.1 y.2.val y.2.property⟩)
  obtain ⟨E, hp, he⟩ := h hjoin hEach
  exact ⟨E, hp, fun i F hF => he (i, ⟨F, hF⟩)⟩

theorem oePinSum_of_fold (hfold : oeFoldStatement) (hem : oeEmptyStatement)
    (hr : oeRulesStatement) (hj : oeJoinPackStatement) (hx : oeJoinExtraStatement)
    (hl : oePinLinearStatement) : oePinSumStatement := by
  intro p d L law C S T N r m n v R B F l hone
  let Good := fun (q : ℝ) (E : Expansion d L) =>
    oePack C q E N r m n v R ∧ oeExtra C q E N r m n v R B.card
  have h0 := hem d L C N r m n v R B.card
  have hjoin : ∀ (a q : ℝ) (E G : Expansion d L), Good 1 E → Good q G →
      Good (|a|+q) (oeBlend a 1 E G) ∧
      ∀ i, (oeBlend a 1 E G).pinnedAt p i B F =
        a * E.pinnedAt p i B F + G.pinnedAt p i B F := by
    intro a q E G hE hG
    have hu := hr d L a 1 E G
    refine ⟨⟨hj d L C a q E G N r m n v R hu hE.1 hG.1,
      hx d L C a q E G N r m n v R B.card hu hE.2 hG.2⟩, ?_⟩
    intro i
    rw [hl p d L law a 1 E G _ _ hE.2.2.2.2.1 hG.2.2.2.2.1, one_mul]
  have hEach : ∀ z ∈ l, ∃ E, Good 1 E ∧ ∀ i,
      |(oeNode N z.2).pin p i B F - E.pinnedAt p i B F| ≤ oePinRate p S T d L i m := by
    intro z hz
    obtain ⟨E, hk, hE, he⟩ := hone z hz
    exact ⟨E, ⟨hk, hE⟩, he⟩
  obtain ⟨E, ⟨hk, hE⟩, he⟩ := hfold d L System l Good (fun u i => (oeNode N u).pin p i B F)
    (fun G i => G.pinnedAt p i B F) (fun i => oePinRate p S T d L i m)
    ⟨h0.1, h0.2.1⟩ (fun i => h0.2.2.2 p i B F) hjoin hEach
  exact ⟨E, hk, hE, he⟩

theorem oeFreeStep_of_components (hlaw : oeLawStatement) (hrank : oeRankStatement)
    (hd : oePartsStatement) (hroot : oeRootStatement) (hone : oeFreeComponentStatement)
    (hsum : oeFreeSumStatement) (hout : oeOutcomeStatement) (htot : oeFreeTotalStatement)
    (hosc : oeOscStatement) : oeFreeStepStatement := by
  intro p d L c hc hx hspec haux hdec hchain hhi hshort ht N r m n v R hs
  have law := hlaw p d L haux
  obtain ⟨he, hfloor⟩ := hrank d L hx hspec
  obtain ⟨l, hl⟩ := hd d L hdec N r m n v R hs
  have h1 := hone p d L c hc law he hchain hhi hshort ht N r m n v R hs (hfloor m hs.1)
  obtain ⟨E, hk, hE⟩ := hsum p d L (oeCost c) N r m n v R l (fun z hz => h1 _ (hl.2.2.2 z hz))
  have hC : 0 < oeCost c := by unfold oeCost; positivity
  refine ⟨E, hout d L _ _ E N r m n v R hC hl.2.1 hk, ?_⟩
  intro i F hf
  rw [(hroot p d L law N r m n v R l hs hl).1 i F hf]
  exact (hE i F hf).trans (htot d L p i F _ _ m n v R hC he (hosc p d L law i n F hf)
    _ hl.1 hl.2.1)

theorem oePinStep_of_components (hlaw : oeLawStatement) (hrank : oeRankStatement)
    (hd : oePartsStatement) (hroot : oeRootStatement) (hone : oePinComponentStatement)
    (hsum : oePinSumStatement) (hout : oeOutcomeStatement) (hend : oeEndMassStatement)
    (htot : oePinTotalStatement) : oePinStepStatement := by
  intro p d L c S T A hc hS hT hx hspec haux hdec hshort ht B N F r m n v R hi hs hj
  have law := hlaw p d L haux
  have hr := (hrank d L hx hspec).2 m hs.1
  obtain ⟨l, hl⟩ := hd d L hdec N r m n v R hs
  have h1 := hone p d L c S T A hc hS hT law hshort ht B N F r m n v R hi hs hj hr
  obtain ⟨E, hk, hE, hbound⟩ := hsum p d L law (oeCost c) S T N r m n v R B F l
    (fun z hz => h1 _ (hl.2.2.2 z hz))
  have hC : 0 < oeCost c := by unfold oeCost; positivity
  obtain ⟨hm, hu⟩ := hend d L _ _ E N r m n v R B.card hC hl.2.1 hE
  refine ⟨E, hout d L _ _ E N r m n v R hC hl.2.1 hk, hE.1, hE.2.1, hm,
    hE.2.2.2.1, hE.2.2.2.2.1, hu, ?_⟩
  intro i
  rw [(hroot p d L law N r m n v R l hs hl).2 i B F hi.2.2.2.1]
  exact (hbound i).trans (htot d L p i S T A m B.card n v R hi.2.1 hr _ hl.1 hl.2.1)

end Parisi
