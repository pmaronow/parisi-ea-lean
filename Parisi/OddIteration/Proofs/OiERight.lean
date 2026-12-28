module
public import Parisi.OddIteration.Statements.Ends

namespace Parisi.OddIteration.Proofs

private theorem oiRight_aux (hP : Parisi.oiEProductStatement)
    (hD : Parisi.oiEDiagonalStatement) (d : Parisi.Dim) (L : Parisi.Side)
    (r : Parisi.Torus d L) (n v R : ℕ) :
    ∀ (J : Parisi.Spatial.Chain d L) (F : Parisi.Spatial.Form d L),
      Parisi.Spatial.Node.OK (⟨J, F⟩ : Parisi.Spatial.Node d L) r n v R →
      ∃ M : Parisi.Spatial.Node d L, M.OK r n v R ∧ Parisi.Spatial.ends M.chain ∧
        Parisi.Spatial.len M.chain = Parisi.Spatial.len J ∧
        M.width = Parisi.Spatial.chainWidth J + F.width ∧
        Parisi.Spatial.applyChain J F.value =
          Parisi.Spatial.applyChain M.chain M.input.value := by
  intro J
  induction J using List.reverseRecOn with
  | nil =>
    intro F hN
    exact ⟨⟨[], F⟩, hN, by simp [Parisi.Spatial.ends, Parisi.Spatial.starts], rfl, rfl, rfl⟩
  | append_singleton J f ih =>
    intro F hN
    cases f with
    | conv s =>
      refine ⟨⟨J ++ [Parisi.Spatial.Factor.conv s], F⟩, hN, ?_, rfl, rfl, rfl⟩
      simp [Parisi.Spatial.ends, Parisi.Spatial.starts]
    | mult C =>
      obtain ⟨hch, hFs, hFo, hw⟩ :
          Parisi.Spatial.chainOK (J ++ [Parisi.Spatial.Factor.mult C]) r n R ∧ F.Small n R ∧
            Parisi.Spatial.IsOdd r F.value ∧
            Parisi.Spatial.chainWidth (J ++ [Parisi.Spatial.Factor.mult C]) + F.width ≤ v := hN
      have hcw : Parisi.Spatial.chainWidth (J ++ [Parisi.Spatial.Factor.mult C]) =
          Parisi.Spatial.chainWidth J + C.width := by
        simp [Parisi.Spatial.chainWidth, Parisi.Spatial.factorWidth]
      have hlen : Parisi.Spatial.len (J ++ [Parisi.Spatial.Factor.mult C]) =
          Parisi.Spatial.len J := by
        simp [Parisi.Spatial.len]
      have hmem : Parisi.Spatial.Factor.mult C ∈ J ++ [Parisi.Spatial.Factor.mult C] := by
        simp
      obtain ⟨hCs, hCe⟩ := hch C hmem
      have hJ : Parisi.Spatial.chainOK J r n R := fun C' hC' =>
        hch C' (List.mem_append.mpr (Or.inl hC'))
      obtain ⟨G, hGs, hGw, hGv⟩ := hP d L C F n R hCs hFs
      have hGo : Parisi.Spatial.IsOdd r G.value := by
        intro σ x
        simp only [hGv]
        rw [hCe σ x, hFo σ x, mul_neg]
      have hGOK : Parisi.Spatial.Node.OK (⟨J, G⟩ : Parisi.Spatial.Node d L) r n v R := by
        show Parisi.Spatial.chainOK J r n R ∧ G.Small n R ∧
          Parisi.Spatial.IsOdd r G.value ∧ Parisi.Spatial.chainWidth J + G.width ≤ v
        exact ⟨hJ, hGs, hGo, by omega⟩
      obtain ⟨M, hMok, hMends, hMlen, hMw, hMeval⟩ := ih G hGOK
      refine ⟨M, hMok, hMends, ?_, ?_, ?_⟩
      · rw [hlen]
        exact hMlen
      · rw [hMw, hcw]
        omega
      · rw [(hD d L J C F.value).1]
        have hfun : (fun σ x => C.value σ x * F.value σ x) = G.value := by
          funext σ x
          rw [hGv]
        rw [hfun]
        exact hMeval

public theorem OiERight : Parisi.oiERightStatement := by
  unfold Parisi.oiERightStatement
  intro hP hD d L N r n v R hN
  obtain ⟨M, h1, h2, h3, h4, h5⟩ := oiRight_aux hP hD d L r n v R N.chain N.input hN
  exact ⟨M, h1, h2, h3, h4, h5⟩

end Parisi.OddIteration.Proofs
