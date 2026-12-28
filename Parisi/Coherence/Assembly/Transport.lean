module
public import Parisi.Coherence.Statements.Transport
public import Parisi.Coherence.Assembly.Law

public section
noncomputable section
namespace Parisi
open Contracts Spatial

theorem coherencePrefix : CoherencePrefixStatement := by
  intro d L s x i j σ τ h
  have hu : u σ i j = u τ i j := by
    funext y
    unfold u
    rw [h i (Nat.lt_succ_of_le (le_max_left _ _)), h j (Nat.lt_succ_of_le (le_max_right _ _))]
  change raw s i j σ x ^ 2 = raw s i j τ x ^ 2
  unfold raw
  rw [hu]

theorem coherenceWindow : CoherenceWindowStatement := by
  intro d L x z i j h
  funext σ
  unfold raw diff
  rw [add_comm x (z-x), sub_add_cancel, ← h x σ, ← h z σ]
  rfl

theorem coherenceAtSite_of_original
    (ho : CoherenceOriginalStatement) (hf : CoherencePrefixStatement)
    (hw : CoherenceWindowStatement) (ht : TorusProfileStatement) :
    CoherenceAtSiteStatement := by
  intro p d L x z i j
  have rows := (ht p d L).2.2.1
  have he := hw d L x z i j (fun y σ => (rows y).2.2.2 σ i j)
  have h := ho p d L _ _ (hf d L (z-x) x i j)
  dsimp only
  rw [he]
  exact ⟨h.1, h.2.symm⟩

theorem coherenceStationary_of_shift
    (hs : CoherenceShiftStatement) (hf : CoherencePrefixStatement)
    (ha : AuxKernelStatement) (hg : GeometryStatement) :
    CoherenceStationaryStatement := by
  intro p d L s i j x y
  have ht := ((hg d).2.2 L).2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, hinv⟩ := ha p d L
  have he := hinv .original ∅ _ _ (hf d L s x i j) (Equiv.addRight (y-x))
    (fun v w => ht v w (y-x))
  have hxy : x + (y-x) = y := by rw [add_comm, sub_add_cancel]
  simpa only [Finset.image_empty, hs d L ht s x (y-x) i j, hxy] using he.symm

theorem coherenceMean_of_stationary
    (hs : CoherenceStationaryStatement) : CoherenceMeanStatement := by
  intro p d L s x i j
  have hc : (Fintype.card (Torus d L) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : (fun y => expect p .original ∅ (fun σ => raw s i j σ y ^ 2)) =
      (fun _ : Torus d L => expect p .original ∅ (fun σ => raw s i j σ x ^ 2)) :=
    funext fun y => hs p d L s i j y x
  rw [normSq, mean, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc]

theorem coherenceTransport_of_site_mean
    (hs : CoherenceAtSiteStatement) (hm : CoherenceMeanStatement) :
    CoherenceTransportStatement := by
  intro p d L x z i j
  exact (hs p d L x z i j).2.trans (hm p d L (z-x) x i j)

end Parisi
