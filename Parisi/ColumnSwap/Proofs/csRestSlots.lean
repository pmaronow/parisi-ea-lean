module
public import Parisi.ColumnSwap.Statements.Exchange

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

private lemma restSlots_column_eq {d : Dim} {L : Side} (J : Chain d L) (n : ℕ)
    (hM : ∀ ρ ρ' : Config d L, (∀ a < n, ρ a = ρ' a) → matrix J ρ = matrix J ρ')
    (b s : Torus d L) (σ τ : Config d L) (h : ∀ a < n, σ a = τ a) :
    column J b s σ = column J b s τ := by
  funext x y
  show matrix J (fun i => σ i ∘ Equiv.swap (y+b) (y+b+s)) false x y
      = matrix J (fun i => τ i ∘ Equiv.swap (y+b) (y+b+s)) false x y
  have hsw : ∀ i < n, (fun i => σ i ∘ Equiv.swap (y+b) (y+b+s)) i
      = (fun i => τ i ∘ Equiv.swap (y+b) (y+b+s)) i := by
    intro i hi
    show σ i ∘ Equiv.swap (y+b) (y+b+s) = τ i ∘ Equiv.swap (y+b) (y+b+s)
    rw [h i hi]
  have hE := hM (fun i => σ i ∘ Equiv.swap (y+b) (y+b+s))
    (fun i => τ i ∘ Equiv.swap (y+b) (y+b+s)) hsw
  exact congrFun (congrFun hE x) y

public theorem csRestSlots : Parisi.csRestSlotsStatement := by
  intro hFB hFM d L N l r b s n v R hOK hL
  have hN : chainOK N.chain r n R ∧ N.input.Small n R ∧ IsOdd r N.input.value ∧ N.width ≤ v :=
    hOK
  have hSm : N.input.Valid n R ∧ N.input.mass ≤ 1 := hN.2.1
  have hM : ∀ ρ ρ' : Config d L, (∀ a < n, ρ a = ρ' a) → matrix N.chain ρ = matrix N.chain ρ' :=
    fun ρ ρ' h => hFM hFB N.chain r n R hN.1 ρ ρ' h
  have hInput : FieldFirst n N.input.value := (hFB n R N.input hSm.1).2.2
  have hKey : ∀ σ τ : Config d L, (∀ a < n, σ a = τ a) →
      rest N l b s σ = rest N l b s τ := by
    intro σ τ h
    have hMat : matrix N.chain σ = matrix N.chain τ := hM σ τ h
    have hCol : column N.chain b s σ = column N.chain b s τ :=
      restSlots_column_eq N.chain n hM b s σ τ h
    have hVal : N.input.value σ = N.input.value τ := funext fun x => hInput x σ τ h
    have hCmb : combine l σ = combine l τ := funext fun x => hL x σ τ h
    unfold rest
    rw [hMat, hCol, hVal, hCmb]
  intro x σ τ h
  exact congrFun (hKey σ τ h) x

end Parisi.ColumnSwap.Proofs
