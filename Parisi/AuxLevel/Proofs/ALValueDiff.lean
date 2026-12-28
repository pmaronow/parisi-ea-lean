module
public import Parisi.AuxLevel.Statements.Derivatives

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma hasDerivAt_along_line {d : Dim} {L : Side} (G : Vec d L → ℝ)
    (hG : Differentiable ℝ G) (P0 e : Vec d L) (φ : ℝ → ℝ) (φ' t : ℝ)
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun u => G (P0 + φ u • e)) (φ' * fderiv ℝ G (P0 + φ t • e) e) t := by
  have h1 : HasDerivAt (fun u => P0 + φ u • e) (φ' • e) t :=
    (hφ.smul_const e).const_add P0
  have h2 := (hG (P0 + φ t • e)).hasFDerivAt.comp_hasDerivAt t h1
  rw [map_smul, smul_eq_mul] at h2
  exact h2

private lemma hasDerivAt_coeff {d : Dim} (i : Fin (depth d)) (m : ℕ) (a t : ℝ) :
    HasDerivAt (fun u : ℝ => if i.val + 1 ≤ m then Real.sqrt (delta d) * (u - a) else 0)
      (if i.val + 1 ≤ m then Real.sqrt (delta d) else 0) t := by
  by_cases h : i.val + 1 ≤ m
  · simp only [h, ↓reduceIte]
    have h0 := ((hasDerivAt_id t).sub_const a).const_mul (Real.sqrt (delta d))
    simpa using h0
  · simp only [h, ↓reduceIte]
    exact hasDerivAt_const t 0

private lemma levelFun_congr_noise {d : Dim} {L : Side} {p : Parameters}
    {z z' : Inputs d L → ℝ} (hn : noisePart z = noisePart z') (s : ℝ) (k : ℕ) :
    levelFun p z s k = levelFun p z' s k := by
  unfold levelFun
  rw [hn]

public theorem ALValueDiff : Parisi.ALValueDiffStatement := by
  unfold Parisi.ALValueDiffStatement Parisi.alValueDiff
  intro p d L hpf hpos z i x m hm t
  dsimp only
  have hG : Differentiable ℝ (levelFun p z 1 m) :=
    ((hpf.2.1 m hm z).1).differentiable (by simp)

  have hfun' : ∀ u : ℝ, levelFun p (alAt z i x u) 1 m
      (pathAt (pathPart (alAt z i x u)) m) =
      levelFun p z 1 m (pathAt (pathPart z) m +
        (if i.val + 1 ≤ m then Real.sqrt (delta d) * (u - z (alIndex i x)) else 0) •
          Pi.single x (1 : ℝ)) := by
    intro u
    rw [(hpos z i x m u).2, levelFun_congr_noise (hpos z i x m u).1 1 m]
  have hfun : (fun u : ℝ => levelFun p (alAt z i x u) 1 m
      (pathAt (pathPart (alAt z i x u)) m)) =
      fun u : ℝ => levelFun p z 1 m (pathAt (pathPart z) m +
        (if i.val + 1 ≤ m then Real.sqrt (delta d) * (u - z (alIndex i x)) else 0) •
          Pi.single x (1 : ℝ)) :=
    funext hfun'

  have hgrad : levelGradient p (alAt z i x t) m x =
      fderiv ℝ (levelFun p z 1 m) (pathAt (pathPart z) m +
        (if i.val + 1 ≤ m then Real.sqrt (delta d) * (t - z (alIndex i x)) else 0) •
          Pi.single x (1 : ℝ)) (Pi.single x (1 : ℝ)) := by
    simp only [levelGradient]
    rw [(hpos z i x m t).2, levelFun_congr_noise (hpos z i x m t).1 1 m]
  have key := hasDerivAt_along_line (levelFun p z 1 m) hG (pathAt (pathPart z) m)
    (Pi.single x (1 : ℝ))
    (fun u => if i.val + 1 ≤ m then Real.sqrt (delta d) * (u - z (alIndex i x)) else 0)
    (if i.val + 1 ≤ m then Real.sqrt (delta d) else 0) t
    (hasDerivAt_coeff i m (z (alIndex i x)) t)
  rw [hfun, hgrad]
  by_cases h : i.val + 1 ≤ m
  · simp only [h, ↓reduceIte] at key ⊢
    exact key
  · simp only [h, ↓reduceIte, zero_mul] at key ⊢
    exact key

end Parisi.AuxLevel.Proofs
