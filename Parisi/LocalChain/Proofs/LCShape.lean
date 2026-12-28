module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

private theorem sum_map_reverse_aux {d : Parisi.Dim} {L : Parisi.Side}
    (g : Parisi.Spatial.Factor d L → ℕ) (J : Parisi.Spatial.Chain d L) :
    (J.reverse.map g).sum = (J.map g).sum :=
  (List.Perm.map g (List.reverse_perm J)).sum_eq

private theorem len_append_aux {d : Parisi.Dim} {L : Parisi.Side}
    (J M : Parisi.Spatial.Chain d L) :
    Parisi.Spatial.len (J ++ M) = Parisi.Spatial.len J + Parisi.Spatial.len M := by
  unfold Parisi.Spatial.len
  rw [List.map_append, List.sum_append]

private theorem chainWidth_append_aux {d : Parisi.Dim} {L : Parisi.Side}
    (J M : Parisi.Spatial.Chain d L) :
    Parisi.Spatial.chainWidth (J ++ M) =
      Parisi.Spatial.chainWidth J + Parisi.Spatial.chainWidth M := by
  unfold Parisi.Spatial.chainWidth
  rw [List.map_append, List.sum_append]

private theorem chainOK_append_aux {d : Parisi.Dim} {L : Parisi.Side}
    (J M : Parisi.Spatial.Chain d L) (r : Parisi.Torus d L) (n R : ℕ) :
    Parisi.Spatial.chainOK (J ++ M) r n R ↔
      Parisi.Spatial.chainOK J r n R ∧ Parisi.Spatial.chainOK M r n R := by
  unfold Parisi.Spatial.chainOK
  constructor
  · intro h
    exact ⟨fun C hC => h C (List.mem_append.mpr (Or.inl hC)),
      fun C hC => h C (List.mem_append.mpr (Or.inr hC))⟩
  · rintro ⟨hJ, hM⟩ C hC
    rcases List.mem_append.mp hC with h | h
    · exact hJ C h
    · exact hM C h

private theorem len_reverse_aux {d : Parisi.Dim} {L : Parisi.Side}
    (J : Parisi.Spatial.Chain d L) :
    Parisi.Spatial.len J.reverse = Parisi.Spatial.len J := by
  unfold Parisi.Spatial.len
  exact sum_map_reverse_aux _ J

private theorem chainWidth_reverse_aux {d : Parisi.Dim} {L : Parisi.Side}
    (J : Parisi.Spatial.Chain d L) :
    Parisi.Spatial.chainWidth J.reverse = Parisi.Spatial.chainWidth J := by
  unfold Parisi.Spatial.chainWidth
  exact sum_map_reverse_aux _ J

private theorem chainOK_reverse_aux {d : Parisi.Dim} {L : Parisi.Side}
    (J : Parisi.Spatial.Chain d L) (r : Parisi.Torus d L) (n R : ℕ) :
    Parisi.Spatial.chainOK J.reverse r n R ↔ Parisi.Spatial.chainOK J r n R := by
  unfold Parisi.Spatial.chainOK
  constructor
  · intro h C hC
    exact h C (List.mem_reverse.mpr hC)
  · intro h C hC
    exact h C (List.mem_reverse.mp hC)

private theorem ends_reverse_aux {d : Parisi.Dim} {L : Parisi.Side}
    (J : Parisi.Spatial.Chain d L) :
    Parisi.Spatial.ends J.reverse ↔ Parisi.Spatial.starts J := by
  unfold Parisi.Spatial.ends
  rw [List.reverse_reverse]

public theorem LCShape : Parisi.LCShapeStatement := by
  unfold Parisi.LCShapeStatement
  intro d L J M r n R
  exact ⟨len_append_aux J M, chainWidth_append_aux J M, chainOK_append_aux J M r n R,
    len_reverse_aux J, chainWidth_reverse_aux J, chainOK_reverse_aux J r n R,
    ends_reverse_aux J⟩

end Parisi.LocalChain.Proofs

public theorem _root_.Parisi.LCShape : Parisi.LCShapeStatement :=
  Parisi.LocalChain.Proofs.LCShape
