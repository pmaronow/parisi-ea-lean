module
public import Parisi.CascadeSamples.Statements.Array

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory Parisi.Cascade OAI.IsingPerceptron

private lemma residual_signed_val (x : Signed) : signed x.val = x := by
  unfold signed
  exact Set.projIcc_of_mem _ x.property

private lemma residual_signed_entry {r : ℕ} (q : Fin (r+1) → UnitQ)
    (hq : ∀ σ, realEntries (readArray q σ) = patch q σ) (σ : Draws r) (i j : ℕ) :
    signed (diagonalPatch 1 (cascadeScalarArray r (height q) σ) i j) = readArray q σ i j := by
  have h : (readArray q σ i j).val = patch q σ i j := congrFun (congrFun (hq σ) i) j
  show signed (patch q σ i j) = readArray q σ i j
  rw [← h]
  exact residual_signed_val (readArray q σ i j)

private lemma residual_signed_block {r : ℕ} (q : Fin (r+1) → UnitQ)
    (hq : ∀ σ, realEntries (readArray q σ) = patch q σ) (σ : Draws r) (n : ℕ) :
    (fun i j : Fin n => signed (arrayBlock (fun τ => diagonalPatch 1 (cascadeScalarArray r (height q) τ)) n σ i j))
      = block n (readArray q σ) := by
  funext i j
  exact residual_signed_entry q hq σ (i : ℕ) (j : ℕ)

public theorem Residual : Parisi.CascadeSamples.ResidualStatement := by
  unfold Parisi.CascadeSamples.ResidualStatement
  intro r b q hb hq n hn F f
  dsimp only
  have hX : ∀ σ : Draws r,
      F (fun i j : Fin n => signed (arrayBlock (fun τ => diagonalPatch 1 (cascadeScalarArray r (height q) τ)) n σ i j))
        = F (block n (readArray q σ)) :=
    fun σ => congrArg F (residual_signed_block q hq σ n)
  have hY : ∀ (σ : Draws r) (k : ℕ),
      f (signed (diagonalPatch 1 (cascadeScalarArray r (height q) σ) 0 k)) = f (readArray q σ 0 k) :=
    fun σ k => congrArg f (residual_signed_entry q hq σ 0 k)
  have h := cascade_patch_integral_GG r n (by omega) b hb (height q) ⟨0, by omega⟩ 1
    (fun B => F (fun i j => signed (B i j))) (fun x => f (signed x))
  try dsimp only at h
  simp only [hX, hY] at h
  exact h

end Parisi.CascadeSamples.Proofs
