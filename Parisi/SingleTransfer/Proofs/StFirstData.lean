module
public import Parisi.SingleTransfer.Statements.Endpoints

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private theorem stfd_const_pair (d : Parisi.Dim) (L : Parisi.Side) :
    Measurable (fun p : Parisi.ST.W d L × Parisi.Spin (Parisi.Torus d L) =>
      (p.1, fun _ : ℕ => p.2)) := by
  refine Measurable.prodMk measurable_fst ?_
  exact Measurable.of_eval fun _ => measurable_snd

private theorem stfd_fill_one (d : Parisi.Dim) (L : Parisi.Side)
    (F : Parisi.Spatial.DisorderTest d L)
    (hFirst : ∀ z, Parisi.Spatial.First 1 (F z)) (w : Parisi.ST.W d L)
    (s : Fin 1 → Parisi.Spin (Parisi.Torus d L)) :
    F w (Parisi.Spatial.fill 1 s) = F w (fun _ : ℕ => s ⟨0, Nat.one_pos⟩) := by
  apply hFirst w
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp [Parisi.Spatial.fill]

private theorem stfd_envelope (d : Parisi.Dim) (L : Parisi.Side)
    (F : Parisi.Spatial.DisorderTest d L) (hFirst : ∀ z, Parisi.Spatial.First 1 (F z))
    (w : Parisi.ST.W d L) :
    Parisi.Spatial.envelope 1 F w = Parisi.ST.mx (Parisi.ST.firstSpin F) w := by
  show Finset.univ.sup' Finset.univ_nonempty
      (fun s : Fin 1 → Parisi.Spin (Parisi.Torus d L) => |F w (Parisi.Spatial.fill 1 s)|) =
    Finset.univ.sup' Finset.univ_nonempty
      (fun σ : Parisi.Spin (Parisi.Torus d L) => |F w (fun _ : ℕ => σ)|)
  apply le_antisymm
  · apply Finset.sup'_le
    intro s _
    rw [stfd_fill_one d L F hFirst w s]
    exact Finset.le_sup' (fun σ : Parisi.Spin (Parisi.Torus d L) => |F w (fun _ : ℕ => σ)|)
      (Finset.mem_univ (s ⟨0, Nat.one_pos⟩))
  · apply Finset.sup'_le
    intro σ _
    have h1 : |F w (fun _ : ℕ => σ)| =
        |F w (Parisi.Spatial.fill 1 (fun _ : Fin 1 => σ))| := by
      rw [stfd_fill_one d L F hFirst w]
    exact h1.le.trans (Finset.le_sup'
      (fun s : Fin 1 → Parisi.Spin (Parisi.Torus d L) => |F w (Parisi.Spatial.fill 1 s)|)
      (Finset.mem_univ _))

public theorem StFirstData : Parisi.StFirstDataStatement := by
  intro d L _ F hF hFirst hNoise
  refine ⟨?_, ?_, ?_⟩
  · exact hF.comp (stfd_const_pair d L)
  · intro w v hwv
    funext σ
    exact congrFun (hNoise w v hwv) (fun _ : ℕ => σ)
  · funext w
    exact stfd_envelope d L F hFirst w

end Parisi.SingleTransfer.Proofs
