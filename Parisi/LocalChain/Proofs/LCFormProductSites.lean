module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem pair_unit (a b : Atom d L) (ha : UnitTest a.test) (hb : UnitTest b.test) :
    UnitTest (lcPair a b).test := by
  unfold UnitTest at ha hb ⊢
  intro σ
  show |a.test σ * b.test σ| ≤ 1
  rw [abs_mul]
  have h1 := ha σ
  have h2 := hb σ
  have h3 : 0 ≤ |a.test σ| := abs_nonneg _
  have h4 : 0 ≤ |b.test σ| := abs_nonneg _
  nlinarith

private theorem pair_atSites (n : ℕ) (a b : Atom d L)
    (ha : AtSites n a.offsets a.test) (hb : AtSites n b.offsets b.test) :
    AtSites n (a.offsets ∪ b.offsets) (lcPair a b).test := by
  unfold AtSites at ha hb ⊢
  intro σ τ h
  have hσa : ∀ i < n, ∀ x ∈ a.offsets, σ i x = τ i x :=
    fun i hi x hx => h i hi x (Finset.mem_union_left _ hx)
  have hσb : ∀ i < n, ∀ x ∈ b.offsets, σ i x = τ i x :=
    fun i hi x hx => h i hi x (Finset.mem_union_right _ hx)
  show a.test σ * b.test σ = a.test τ * b.test τ
  rw [ha σ τ hσa, hb σ τ hσb]

private theorem pair_card (a b : Atom d L) (W V : ℕ)
    (ha : a.offsets.card ≤ W) (hb : b.offsets.card ≤ V) :
    (a.offsets ∪ b.offsets).card ≤ W + V :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)

private theorem pair_radius (a b : Atom d L) (R : ℕ)
    (ha : ∀ x ∈ a.offsets, radius x ≤ R) (hb : ∀ x ∈ b.offsets, radius x ≤ R) :
    ∀ x ∈ a.offsets ∪ b.offsets, radius x ≤ R := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact ha x h
  · exact hb x h

private theorem product_valid (F G : Form d L) (n R : ℕ)
    (hF : F.Valid n R) (hG : G.Valid n R) : (lcTimes F G).Valid n R := by
  unfold Form.Valid at hF hG ⊢
  intro c hc
  change c ∈ F.atoms.flatMap (fun a => G.atoms.map (lcPair a)) at hc
  obtain ⟨a, ha, hc'⟩ := List.mem_flatMap.mp hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hF a ha
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hG b hb
  exact ⟨pair_unit a b ha1 hb1, pair_atSites n a b ha2 hb2,
    pair_card a b F.width G.width ha3 hb3, pair_radius a b R ha4 hb4⟩

public theorem LCFormProductSites : Parisi.LCFormProductSitesStatement := by
  unfold Parisi.LCFormProductSitesStatement
  intro d L F G n R hF hG
  exact product_valid F G n R hF hG

end Parisi.LocalChain.Proofs

namespace Parisi

public theorem LCFormProductSites : LCFormProductSitesStatement :=
  LocalChain.Proofs.LCFormProductSites

end Parisi
