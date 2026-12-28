module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem absorb_of_trim_prod_sums
    (hTrim : Parisi.LCTrimStatement)
    (hSP : Parisi.LCFormSmallProductStatement)
    (hPS : Parisi.LCFormProductSumsStatement) : Parisi.LCAbsorbStatement := by
  intro d L hS J F G r n R hJ hF hG hodd
  obtain ⟨A, B, M, hAS, hAe, hBS, hBe, hMok, hst, hen, hlen, hw, hmat⟩ :=
    hTrim hS J r n R hJ
  have hHS := hSP F A n R hF hAS
  have hUS := hSP B G n R hBS hG
  refine ⟨lcTimes F A, lcTimes B G, M, hHS.1, hUS.1, ?_, hMok, hst, hen, hlen, ?_, ?_⟩
  · exact (hUS.2 r hBe).1 hodd
  · show (F.width + A.width) + chainWidth M + (B.width + G.width) =
      F.width + chainWidth J + G.width
    omega
  · intro σ x
    have hU : ∀ y, (lcTimes B G).value σ y = B.value σ y * G.value σ y :=
      fun y => (hPS B G).2 σ y
    have hH : (lcTimes F A).value σ x = F.value σ x * A.value σ x := (hPS F A).2 σ x
    simp only [applyChain, act, hH, hU, hmat, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring

public theorem LCAbsorbStep : Parisi.LCAbsorbStepStatement := by
  intro hTrim hSP hPS
  exact absorb_of_trim_prod_sums hTrim hSP hPS

end Parisi.LocalChain.Proofs
