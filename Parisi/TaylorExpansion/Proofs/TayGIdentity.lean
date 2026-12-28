module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private theorem tayG_alg (S mat mv aa sh iv ph tw vv : ℝ)
    (hmy : S * mv = iv * ph * tw) (hvy : vv = sh + 2 * aa) :
    2 * S * (mat * mv * aa) + S * (mat * mv * sh) = mat * (iv * ph * tw) * vv := by
  subst hvy
  rw [← hmy]
  ring

public theorem TayGIdentity : Parisi.TayGIdentityStatement := by
  unfold Parisi.TayGIdentityStatement
  intro d L hA N m n R b s a w M f hM hf
  unfold tayGIdentity
  obtain ⟨_, _, _, hMv⟩ := hM
  obtain ⟨_, _, _, hV⟩ := hf
  intro σ x
  dsimp only [tayGChild, tayGSignal]
  rw [(hA N.chain M s f.value σ x).2, (hA N.chain M s (tayGShift b s a).field σ x).1]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have hMy := hMv σ y
  have hVy := hV σ y
  have hW : tayWord (a :: w) (y + b) s σ
      = pairScore (y + b) s σ a.1 a.2 * tayWord w (y + b) s σ := by
    simp only [tayWord, List.map_cons, List.prod_cons]
  have hP : pairScore (y + b) s σ a.1 a.2
      = -(tayGPhi b s a σ y * tayGV b s a σ y) := rfl
  have key := tayG_alg (tayGScale m) (matrix N.chain σ false x y) (M.value σ y)
    (act (convolve s) (f.value σ) y) ((tayGShift b s a).field σ y)
    (N.input.value σ y) (tayGPhi b s a σ y) (tayWord w (y + b) s σ)
    (tayGV b s a σ y) hMy hVy
  rw [key, hW, hP]
  ring

end Parisi.TaylorExpansion.Proofs
