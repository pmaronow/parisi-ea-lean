module
public import Parisi.SingleTransfer.Statements.Symmetry

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.ST

variable {d : Dim} {L : Side}

private theorem sym2_map_add_neg (a : Torus d L) (s : Sym2 (Torus d L)) :
    (s.map (fun x => a + x)).map (fun x => -a + x) = s := by
  refine Sym2.ind (fun x y => ?_) s
  simp [Sym2.map_mk]

private theorem shiftCol_neg_shiftCol (a : Torus d L) (i : Col d L) :
    shiftCol (-a) (shiftCol a i) = i := by
  rcases i with x | e
  · show Sum.inl (-a + (a + x)) = Sum.inl x
    simp
  · apply congrArg Sum.inr
    apply Subtype.ext
    show (e.val.map (fun x => a + x)).map (fun x => -a + x) = e.val
    exact sym2_map_add_neg a e.val

private theorem shiftCol_shift_neg (a : Torus d L) (i : Col d L) :
    shiftCol a (shiftCol (-a) i) = i := by
  have h := shiftCol_neg_shiftCol (-a) i
  rwa [neg_neg] at h

private theorem edgeSign_shiftX (a : Torus d L) (σ : Parisi.ST.X d L)
    (s : Sym2 (Torus d L)) :
    ∀ (h : ¬ s.IsDiag) (h' : ¬ (s.map (fun x => a + x)).IsDiag),
      edgeSign (shiftX a σ) ⟨s, h⟩ = edgeSign σ ⟨s.map (fun x => a + x), h'⟩ := by
  refine Sym2.ind (fun x y => ?_) s
  intro h h'
  rfl

private theorem feature_shiftX (a : Torus d L) (σ : Parisi.ST.X d L) (i : Col d L) :
    feature (shiftX a σ) i = feature σ (shiftCol a i) := by
  rcases i with x | ⟨s, h⟩
  · rfl
  · exact edgeSign_shiftX a σ s h (fun hd => h ((Sym2.isDiag_map (add_right_injective a)).mp hd))

public theorem StShiftIndex : Parisi.StShiftIndexStatement := by
  intro d L a
  exact ⟨Function.bijective_iff_has_inverse.mpr
      ⟨shiftCol (-a), shiftCol_neg_shiftCol a, shiftCol_shift_neg a⟩,
    shiftCol_neg_shiftCol a, fun σ i => feature_shiftX a σ i⟩

end Parisi.SingleTransfer.Proofs
