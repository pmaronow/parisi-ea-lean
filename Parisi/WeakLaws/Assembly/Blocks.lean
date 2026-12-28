module
public import Parisi.WeakLaws.Statements.Blocks

@[expose] public section
namespace Parisi

theorem wlBlockPull : wlBlockPullStatement := by
  intro C k n F
  suffices h : Continuous (fun R : Fin k → Overlaps C => fun i => block n (R i)) from
    F.continuous.comp h
  exact continuous_pi fun i => continuous_pi fun a => continuous_pi fun b =>
    (continuous_apply b.val).comp ((continuous_apply a.val).comp (continuous_apply i))

theorem wlBlockMul_of_lift (hl : wlBlockLiftStatement) : wlBlockMulStatement := by
  rintro C k f ⟨m, F, hf⟩ g ⟨n, G, hg⟩
  obtain ⟨F', hF⟩ := hl C k m (max m n) (le_max_left _ _) F
  obtain ⟨G', hG⟩ := hl C k n (max m n) (le_max_right _ _) G
  refine ⟨max m n, F' * G', fun R => ?_⟩
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, hf R, hg R, hF R, hG R]

theorem wlBlockFamily_of_mul_coordinate (hm : wlBlockMulStatement)
    (hc : wlBlockCoordinateStatement) : wlBlockFamilyStatement := by
  intro C k
  refine ⟨⟨0, 1, fun _ => rfl⟩, hm C k, ?_⟩
  intro R S h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hi
  obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
  obtain ⟨f, hf, he⟩ := hc C k i a b
  refine ⟨f, hf, ?_⟩
  rw [he R, he S]
  exact fun hval => hb (Subtype.ext hval)

theorem wlBlockTests_of_pull (hp : wlBlockPullStatement) : wlBlockTestsStatement := by
  intro C k P Q
  constructor
  · intro h n F
    exact h ⟨_, hp C k n F⟩ ⟨n, F, fun _ => rfl⟩
  · rintro h f ⟨n, F, hf⟩
    unfold wlTest
    simp only [hf]
    exact h n F

theorem wlBlocks_of_density_family_tests (hd : wlDensityStatement)
    (hf : wlBlockFamilyStatement) (ht : wlBlockTestsStatement) : wlBlocksStatement :=
  fun C k P Q => (hd _ P Q _ (hf C k)).trans (ht C k P Q)

theorem wlBlocks_of_parts (hd : wlDensityStatement) (hl : wlBlockLiftStatement)
    (hc : wlBlockCoordinateStatement) : wlBlocksStatement :=
  wlBlocks_of_density_family_tests hd (wlBlockFamily_of_mul_coordinate (wlBlockMul_of_lift hl) hc)
    (wlBlockTests_of_pull wlBlockPull)

end Parisi
