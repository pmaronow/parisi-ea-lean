module
public import Parisi.TaylorExpansion.Statements.Evaluation

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem tlf_first_mul {n : ℕ} {F G : Spatial.Test d L}
    (hF : Spatial.First n F) (hG : Spatial.First n G) :
    Spatial.First n (fun σ => F σ * G σ) := by
  intro σ τ h
  show F σ * G σ = F τ * G τ
  rw [hF σ τ h, hG σ τ h]

private theorem tlf_applyChain_first {n : ℕ} {J : Spatial.Chain d L}
    {ψ : Spatial.Field d L}
    (hJ : ∀ x y, Spatial.First n (fun σ => Spatial.matrix J σ false x y))
    (hψ : Spatial.FieldFirst n ψ) (x : Torus d L) :
    Spatial.First n (fun σ => Spatial.applyChain J ψ σ x) := by
  intro σ τ h
  have hsum : ∀ y, Spatial.First n (fun σ => Spatial.matrix J σ false x y * ψ σ y) :=
    fun y => tlf_first_mul (hJ x y) (hψ y)
  show ∑ y, Spatial.matrix J σ false x y * ψ σ y =
    ∑ y, Spatial.matrix J τ false x y * ψ τ y
  exact Finset.sum_congr rfl fun y _ => hsum y σ τ h

private theorem tlf_highField_first {n a b : ℕ} (s x : Torus d L)
    (ha : a < n) (hb : b < n) :
    Spatial.First n (fun σ => Spatial.highField s a b σ x) := by
  intro σ τ h
  have hu : Parisi.u σ a b = Parisi.u τ a b := by
    funext y
    simp only [Parisi.u, h a ha, h b hb]
  have hr : Spatial.raw s a b σ = Spatial.raw s a b τ := by
    simp only [Spatial.raw, hu]
  show Spatial.act (Spatial.high d L) (Spatial.raw s a b σ) x =
    Spatial.act (Spatial.high d L) (Spatial.raw s a b τ) x
  rw [hr]

private theorem tlf_shiftField_first {n : ℕ} (S : Spatial.Shift d L)
    (ha : S.a < n) (hb : S.a' < n) :
    Spatial.FieldFirst n S.field := by
  intro x
  exact tlf_highField_first (n := n) S.s (x + S.b) ha hb

public theorem TayListFirst : Parisi.TayListFirstStatement := by
  unfold Parisi.TayListFirstStatement
  intro d L hS C E N r m n R hT
  unfold Parisi.taySlots at hS
  obtain ⟨hForm, hChain, -⟩ := hS
  unfold Parisi.Spatial.taylorOK at hT
  obtain ⟨-, -, hCh, hSg⟩ := hT
  unfold Parisi.tayListFirst
  constructor
  · intro a ha
    obtain ⟨hNode, -, -, -⟩ := hCh a ha
    obtain ⟨hJ, hSmall, -, -⟩ := hNode
    obtain ⟨hValid, -⟩ := hSmall
    intro x
    exact tlf_applyChain_first (fun x' y => hChain _ _ _ _ hJ x' y)
      (hForm _ _ _ hValid) x
  · intro a ha
    obtain ⟨hEm, -, -, -⟩ := hSg a ha
    obtain ⟨hJ, -, -, hSh⟩ := hEm
    obtain ⟨-, -, -, -, ha1, ha2, -⟩ := hSh
    intro x
    exact tlf_applyChain_first (fun x' y => hChain _ _ _ _ hJ x' y)
      (tlf_shiftField_first a.2.shift ha1 ha2) x

end Parisi.TaylorExpansion.Proofs
