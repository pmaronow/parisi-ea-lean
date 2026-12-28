module
public import Parisi.Branch.Statements.Flip

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private theorem flip_at_site {n : ℕ} (x : Parisi.Branch.Site n) :
    Parisi.Branch.Site.flip x x.i = false := by
  simp [Parisi.Branch.Site.flip]

private theorem flip_at_other {n : ℕ} (x : Parisi.Branch.Site n) (j : x.D.V) (h : j ≠ x.i) :
    Parisi.Branch.Site.flip x j = true := by
  simp [Parisi.Branch.Site.flip, h]

private theorem sign_false : Parisi.sign false = -1 := by
  simp [Parisi.sign]

private theorem edge_sign_flip {n : ℕ} (x : Parisi.Branch.Site n)
    (j : {j : x.D.V // j ≠ x.i}) :
    Parisi.edgeSign (Parisi.Branch.Site.flip x) (newEdge x.i j) = -1 := by
  have hi := flip_at_site x
  have hj := flip_at_other x j.val j.property
  show Parisi.sign (Parisi.Branch.Site.flip x x.i) *
    Parisi.sign (Parisi.Branch.Site.flip x j.val) = -1
  rw [hi, hj]
  simp [Parisi.sign]

private theorem drop_changeSpin {n : ℕ} (x : Parisi.Branch.Site n) (σ : Spin x.D.V) :
    dropSite x.i (Parisi.Branch.Site.changeSpin x σ) = dropSite x.i σ := by
  funext j
  show decide (Parisi.Branch.Site.flip x j.val = σ j.val) = σ j.val
  rw [flip_at_other x j.val j.property]
  generalize σ j.val = b
  cases b <;> rfl

private theorem site_changeSpin {n : ℕ} (x : Parisi.Branch.Site n) (σ : Spin x.D.V) :
    Parisi.Branch.Site.changeSpin x σ x.i = !(σ x.i) := by
  show decide (Parisi.Branch.Site.flip x x.i = σ x.i) = !(σ x.i)
  rw [flip_at_site x]
  generalize σ x.i = b
  cases b <;> rfl

private theorem H_turn {n : ℕ} (x : Parisi.Branch.Site n) (z : x.Z) :
    x.H (x.turn z) = -x.H z := by
  show Real.sqrt x.d.p.γ * (Parisi.sign (Parisi.Branch.Site.flip x x.i) * z (.inl x.i)) =
    -(Real.sqrt x.d.p.γ * z (.inl x.i))
  rw [flip_at_site x, sign_false]
  ring

private theorem parts_turn {n : ℕ} (x : Parisi.Branch.Site n) (z : x.Z) :
    (x.parts (x.turn z)).2.1 = -(x.parts z).2.1 := by
  funext j
  show Parisi.Local.gaugeNoise (Parisi.Branch.Site.flip x) z (Sum.inr (newEdge x.i j)) =
    -(z (Sum.inr (newEdge x.i j)))
  show Parisi.feature (Parisi.Branch.Site.flip x) (Sum.inr (newEdge x.i j)) *
    z (Sum.inr (newEdge x.i j)) = -(z (Sum.inr (newEdge x.i j)))
  show Parisi.edgeSign (Parisi.Branch.Site.flip x) (newEdge x.i j) *
    z (Sum.inr (newEdge x.i j)) = -(z (Sum.inr (newEdge x.i j)))
  rw [edge_sign_flip x j]
  ring

public theorem BranchFlipSigns : Parisi.BranchFlipSignsStatement := by
  intro n x
  exact ⟨fun σ => ⟨drop_changeSpin x σ, site_changeSpin x σ⟩,
    fun z => ⟨H_turn x z, parts_turn x z⟩⟩

end Parisi.Branch.Proofs
