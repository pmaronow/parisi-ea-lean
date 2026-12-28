module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem lcHE_pow_first {d : Dim} {L : Side} {F : Test d L} {n : ℕ} (m : ℕ)
    (hF : First n F) : First n (fun σ => |F σ| ^ (2 * m)) := by
  intro σ τ h
  exact congrArg (fun t => |t| ^ (2 * m)) (hF σ τ h)

private theorem lcHE_pullback {d : Dim} {L : Side} (x y : Torus d L)
    (π : Equiv.Perm (Torus d L)) (hx : π 0 = x) (hy : π (Parisi.Spatial.unit d L) = y)
    (hact : ∀ (v : Vec d L) z, act (torusK d L) (v ∘ π) z = act (torusK d L) v (π z))
    (σ : Config d L) :
    lcHighEdge 0 (Parisi.Spatial.unit d L) (fun a => σ a ∘ π) = lcHighEdge x y σ := by
  have hu : u (fun a => σ a ∘ π) 0 1 = u σ 0 1 ∘ π := by
    funext z
    rfl
  simp only [lcHighEdge]
  rw [hu, hact, hact, hx, hy]

public theorem LCHighEdgeExpect : Parisi.LCHighEdgeExpectStatement := by
  unfold Parisi.LCHighEdgeExpectStatement
  intro d L p i haux x y π hx hy hiso hact hfirst m
  obtain ⟨_, _, _, _, _, _, _, hperm⟩ := haux
  have hE := hperm i ∅ 2 (fun σ => |lcHighEdge 0 (Parisi.Spatial.unit d L) σ| ^ (2 * m))
    (lcHE_pow_first m hfirst) π hiso
  rw [Finset.image_empty] at hE
  refine Eq.trans ?_ hE
  congr 1
  funext σ
  rw [lcHE_pullback x y π hx hy hact σ]

end Parisi.LocalChain.Proofs
