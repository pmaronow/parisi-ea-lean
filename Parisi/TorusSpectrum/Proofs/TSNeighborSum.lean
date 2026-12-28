module
public import Parisi.TorusSpectrum.Statements.Fourier

namespace Parisi.TorusSpectrum.Proofs

private lemma neighbors_eq_image (d : Dim) (L : Side) (x : Torus d L) :
    Finset.univ.image (Sum.elim (fun i : Axis d => x + axis i) (fun i : Axis d => x - axis i))
      = (neighbors x).val := by
  have hn : (neighbors x).val =
      (Finset.univ.image (fun i : Axis d => x + axis i)) ∪
        (Finset.univ.image (fun i : Axis d => x - axis i)) := rfl
  rw [hn]
  ext y
  constructor
  · intro hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
    rcases z with i | i
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro hy
    rcases Finset.mem_union.mp hy with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, rfl⟩

private lemma signed_injOn (d : Dim) (L : Side) (x : Torus d L)
    (h : (neighbors x).val.card = 2 * d.val) :
    Set.InjOn (Sum.elim (fun i : Axis d => x + axis i) (fun i : Axis d => x - axis i))
      (Finset.univ : Finset (Axis d ⊕ Axis d)) := by
  have himg := neighbors_eq_image d L x
  have hc : (Finset.univ.image
      (Sum.elim (fun i : Axis d => x + axis i) (fun i : Axis d => x - axis i))).card
      = (Finset.univ : Finset (Axis d ⊕ Axis d)).card := by
    rw [himg, h, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]
  exact Finset.card_image_iff.mp hc

public theorem TSNeighborSum : Parisi.TSNeighborSumStatement := by
  unfold Parisi.TSNeighborSumStatement
  intro d L x hcard v
  have hinj := signed_injOn d L x hcard
  rw [← neighbors_eq_image d L x, Finset.sum_image hinj, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr]

end Parisi.TorusSpectrum.Proofs
