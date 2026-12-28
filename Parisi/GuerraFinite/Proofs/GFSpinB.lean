module
public import Parisi.GuerraFinite.Statements.Sections

namespace Parisi.GuerraFinite.Proofs

open Cascade

public theorem GFSpinB : Parisi.GFSpinBStatement := by
  unfold GFSpinBStatement
  intro hprod V _ _ r p q h a z α
  unfold GFSpinProductStatement at hprod

  have key : ∀ σ : Spin V,
      gfHB p q (a, z) (α, σ) + gfField h σ =
        gfField (fun i => gfShift (gfZ p q 0) h a i +
          gfWalk (gfGap (gfZ p q)) (pathMarks α z) i) σ := by
    intro σ
    simp only [gfHB, gfTree, gfField, gfShift]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hZ : gfSpinZ h (fun σ => gfHB p q (a, z) (α, σ)) =
      partition (gfField (fun i => gfShift (gfZ p q 0) h a i +
        gfWalk (gfGap (gfZ p q)) (pathMarks α z) i)) := by
    unfold gfSpinZ
    congr 1
    funext σ
    exact key σ
  rw [hZ, hprod V]
  congr 1
  simp only [gfSiteSum, gfPay, zero_add]

end Parisi.GuerraFinite.Proofs
