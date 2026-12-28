module
public import Parisi.ComparisonRecursion.Statements.Path

namespace Parisi.ComparisonRecursion.Proofs

open Parisi.Spatial

private lemma crTP_torusK_add {d : Dim} {L : Side}
    (htr : ∀ x y z : Parisi.Torus d L, Parisi.torusDist (x + z) (y + z) = Parisi.torusDist x y)
    (x y z : Parisi.Torus d L) :
    Parisi.torusK d L (x + z) (y + z) = Parisi.torusK d L x y := by
  simp only [Parisi.torusK, htr x y z]

private lemma crTP_row_of_u {d : Dim} {L : Side} (s : Parisi.Torus d L) (a b : ℕ)
    (σ τ : Parisi.Spatial.Config d L) (h : Parisi.u σ a b = Parisi.u τ a b)
    (x : Parisi.Torus d L) :
    row s a b σ x = row s a b τ x := by
  show diff s (act (torusK d L) (Parisi.u σ a b)) x
      + torusK d L 0 s * diff s (Parisi.u σ a b) x
    = diff s (act (torusK d L) (Parisi.u τ a b)) x
      + torusK d L 0 s * diff s (Parisi.u τ a b) x
  rw [h]

private lemma crTP_first_row {d : Dim} {L : Side} (s : Parisi.Torus d L) (x : Parisi.Torus d L)
    (m : ℕ) :
    Parisi.Spatial.First 2
      (fun σ : Parisi.Spatial.Config d L => |row s 0 1 σ x| ^ (2 * m)) := by
  intro σ τ h
  have h0 : σ 0 = τ 0 := h 0 (by norm_num)
  have h1 : σ 1 = τ 1 := h 1 (by norm_num)
  have hu : Parisi.u σ 0 1 = Parisi.u τ 0 1 := by
    funext y
    simp only [Parisi.u, h0, h1]
  show |row s 0 1 σ x| ^ (2 * m) = |row s 0 1 τ x| ^ (2 * m)
  rw [crTP_row_of_u s 0 1 σ τ hu x]

private lemma crTP_row_translate {d : Dim} {L : Side}
    (hK : ∀ x y z : Parisi.Torus d L, Parisi.torusK d L (x + z) (y + z) = Parisi.torusK d L x y)
    (s b : Parisi.Torus d L) (σ : Parisi.Spatial.Config d L) :
    row s 0 1 (fun a => σ a ∘ Equiv.addRight b) 0 = row s 0 1 σ b := by
  have hu : ∀ y : Parisi.Torus d L,
      Parisi.u (fun a => σ a ∘ Equiv.addRight b) 0 1 y = Parisi.u σ 0 1 (y + b) :=
    fun y => rfl
  have hact : ∀ x : Parisi.Torus d L,
      act (torusK d L) (Parisi.u (fun a => σ a ∘ Equiv.addRight b) 0 1) x =
        act (torusK d L) (Parisi.u σ 0 1) (x + b) := by
    intro x
    show ∑ y, torusK d L x y * Parisi.u (fun a => σ a ∘ Equiv.addRight b) 0 1 y =
      ∑ y, torusK d L (x + b) y * Parisi.u σ 0 1 y
    calc ∑ y, torusK d L x y * Parisi.u (fun a => σ a ∘ Equiv.addRight b) 0 1 y
        = ∑ y, torusK d L (x + b) (y + b) * Parisi.u σ 0 1 (y + b) :=
          Finset.sum_congr rfl fun y _ => by rw [hK x y b, hu y]
      _ = ∑ y, torusK d L (x + b) y * Parisi.u σ 0 1 y :=
          Equiv.sum_comp (Equiv.addRight b) (fun y => torusK d L (x + b) y * Parisi.u σ 0 1 y)
  show diff s (act (torusK d L) (Parisi.u (fun a => σ a ∘ Equiv.addRight b) 0 1)) 0
      + torusK d L 0 s * diff s (Parisi.u (fun a => σ a ∘ Equiv.addRight b) 0 1) 0
    = diff s (act (torusK d L) (Parisi.u σ 0 1)) b
      + torusK d L 0 s * diff s (Parisi.u σ 0 1) b
  unfold diff
  rw [hact 0, hact (0 + s), hu 0, hu (0 + s)]
  simp only [zero_add, add_comm s b]

public theorem CRTranslatePower : Parisi.CRTranslatePowerStatement := by
  intro hG p d L hA b s m i
  have htr : ∀ x y z : Parisi.Torus d L,
      Parisi.torusDist (x + z) (y + z) = Parisi.torusDist x y :=
    fun x y z => ((hG d).2.2 L).2.2.2.2.1 x y z
  have hK : ∀ x y z : Parisi.Torus d L,
      Parisi.torusK d L (x + z) (y + z) = Parisi.torusK d L x y :=
    fun x y z => crTP_torusK_add htr x y z
  have hiso : ∀ x y : Parisi.Torus d L,
      Parisi.torusDist (Equiv.addRight b x) (Equiv.addRight b y) = Parisi.torusDist x y :=
    fun x y => htr x y b
  refine ⟨crTP_first_row s b m, ?_⟩
  have hG0 : Parisi.Spatial.First 2
      (fun σ : Parisi.Spatial.Config d L => |row s 0 1 σ 0| ^ (2 * m)) :=
    crTP_first_row s 0 m
  have key := hA.2.2.2.2.2.2.2 i ∅ 2 _ hG0 (Equiv.addRight b) hiso
  rw [Finset.image_empty] at key
  have hfun : ∀ σ : Parisi.Spatial.Config d L,
      |row s 0 1 (fun a => σ a ∘ Equiv.addRight b) 0| ^ (2 * m) = crPower b s m (1, 0) σ := by
    intro σ
    show |row s 0 1 (fun a => σ a ∘ Equiv.addRight b) 0| ^ (2 * m) = |row s 0 1 σ b| ^ (2 * m)
    rw [crTP_row_translate hK s b σ]
  calc expect p i ∅ (crPower b s m (1, 0))
      = expect p i ∅ (fun σ => |row s 0 1 (fun a => σ a ∘ Equiv.addRight b) 0| ^ (2 * m)) :=
        congrArg (expect p i ∅) (funext fun σ => (hfun σ).symm)
    _ = expect p i ∅ (fun σ => |row s 0 1 σ 0| ^ (2 * m)) := key
    _ = rowMoment p i m s := rfl

end Parisi.ComparisonRecursion.Proofs
