module
public import Parisi.AuxLevel.Statements.Spatial

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem gradHi_sq_first (d : Dim) (L : Side) :
    First 2 (fun σ : Config d L => gradHi d L σ 0 ^ 2) := by
  intro σ τ h
  have h0 : σ 0 = τ 0 := h 0 (by norm_num)
  have h1 : σ 1 = τ 1 := h 1 (by norm_num)
  have hu : u σ 0 1 = u τ 0 1 := by
    funext x
    simp only [u, h0, h1]
  simp only [gradHi, highField, raw, hu]

private theorem addLeft_dist (d : Dim) (L : Side) (htr : alTranslation d L)
    (x : Torus d L) (a b : Torus d L) :
    torusDist ((Equiv.addLeft x : Equiv.Perm (Torus d L)) a)
      ((Equiv.addLeft x : Equiv.Perm (Torus d L)) b) = torusDist a b := by
  show torusDist (x + a) (x + b) = torusDist a b
  rw [add_comm x a, add_comm x b]
  exact htr a b x

private theorem moved_expect (p : Parameters) (d : Dim) (L : Side) (haux : auxFacts p d L)
    (htr : alTranslation d L) (x : Torus d L) :
    expect p .auxiliary ∅ (fun σ => gradHi d L (move σ x) 0 ^ 2) =
      expect p .auxiliary ∅ (fun σ => gradHi d L σ 0 ^ 2) := by
  obtain ⟨-, -, -, -, -, -, -, hsym⟩ := haux
  have hs := hsym .auxiliary ∅ 2 (fun σ => gradHi d L σ 0 ^ 2) (gradHi_sq_first d L)
    (Equiv.addLeft x) (addLeft_dist d L htr x)
  rw [Finset.image_empty] at hs
  exact hs

public theorem ALSiteMoment : Parisi.ALSiteMomentStatement := by
  unfold ALSiteMomentStatement
  intro p d L haux htr hmove x
  have hfun : (fun σ : Config d L => gradHi d L σ x ^ 2) =
      (fun σ : Config d L => gradHi d L (move σ x) 0 ^ 2) := by
    funext σ
    rw [hmove σ x]
  show expect p .auxiliary ∅ (fun σ => gradHi d L σ x ^ 2) =
    expect p .auxiliary ∅ (fun σ => gradHi d L σ 0 ^ 2)
  rw [hfun]
  exact moved_expect p d L haux htr x

end Parisi.AuxLevel.Proofs
