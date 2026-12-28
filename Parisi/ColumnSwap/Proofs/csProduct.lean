module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private def pAtom (a b : Atom d L) : Atom d L where
  scalar := a.scalar * b.scalar
  offsets := a.offsets ∪ b.offsets
  test := fun σ => a.test σ * b.test σ

private def pForm (k l : ℕ) (U V : Form d L) : Form d L where
  width := k + l
  atoms := U.atoms.flatMap fun a => V.atoms.map (pAtom a)

private theorem pForm_atoms (k l : ℕ) (U V : Form d L) :
    (pForm k l U V).atoms = U.atoms.flatMap fun a => V.atoms.map (pAtom a) := rfl

private theorem flat_sum (G : Atom d L → ℝ) (hG : ∀ a b, G (pAtom a b) = G a * G b)
    (A B : List (Atom d L)) :
    ((A.flatMap fun a => B.map (pAtom a)).map G).sum = (A.map G).sum * (B.map G).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have hB : ((B.map (pAtom a)).map G).sum = G a * (B.map G).sum := by
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro b _
      simp only [Function.comp_apply, hG]
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, hB, List.map_cons,
      List.sum_cons]
    ring

private theorem pForm_mass (k l : ℕ) (U V : Form d L) :
    (pForm k l U V).mass = U.mass * V.mass := by
  have hG : ∀ a b : Atom d L, |(pAtom a b).scalar| = |a.scalar| * |b.scalar| := by
    intro a b
    simp only [pAtom, abs_mul]
  change ((pForm k l U V).atoms.map fun a => |a.scalar|).sum =
    (U.atoms.map fun a => |a.scalar|).sum * (V.atoms.map fun a => |a.scalar|).sum
  rw [pForm_atoms]
  exact flat_sum (fun c : Atom d L => |c.scalar|) hG U.atoms V.atoms

private theorem pForm_value (k l : ℕ) (U V : Form d L) :
    (pForm k l U V).value = fun σ z => U.value σ z * V.value σ z := by
  funext σ z
  have hG : ∀ a b : Atom d L,
      (fun c : Atom d L => c.scalar * c.test (move σ z)) (pAtom a b) =
        (fun c : Atom d L => c.scalar * c.test (move σ z)) a *
        (fun c : Atom d L => c.scalar * c.test (move σ z)) b := by
    intro a b
    simp only [pAtom]
    ring
  change ((pForm k l U V).atoms.map fun a => a.scalar * a.test (move σ z)).sum =
    (U.atoms.map fun a => a.scalar * a.test (move σ z)).sum *
      (V.atoms.map fun a => a.scalar * a.test (move σ z)).sum
  rw [pForm_atoms]
  exact flat_sum (fun c : Atom d L => c.scalar * c.test (move σ z)) hG U.atoms V.atoms

private theorem csp_unit {F G : Test d L} (hF : UnitTest F) (hG : UnitTest G) :
    UnitTest (fun σ => F σ * G σ) := by
  unfold UnitTest at hF hG ⊢
  intro σ
  rw [abs_mul]
  nlinarith [hF σ, hG σ, abs_nonneg (F σ), abs_nonneg (G σ)]

private theorem csp_atSites {n : ℕ} {A B : Finset (Torus d L)} {F G : Test d L}
    (hF : AtSites n A F) (hG : AtSites n B G) :
    AtSites n (A ∪ B) (fun σ => F σ * G σ) := by
  unfold AtSites at hF hG ⊢
  intro σ τ h
  have h1 : F σ = F τ := hF σ τ fun i hi x hx => h i hi x (Finset.mem_union_left _ hx)
  have h2 : G σ = G τ := hG σ τ fun i hi x hx => h i hi x (Finset.mem_union_right _ hx)
  show F σ * G σ = F τ * G τ
  rw [h1, h2]

private theorem pForm_valid {n R k l : ℕ} {U V : Form d L} (hU : U.Valid n R)
    (hV : V.Valid n R) (hUk : U.width ≤ k) (hVl : V.width ≤ l) :
    (pForm k l U V).Valid n R := by
  intro c hc
  rw [pForm_atoms, List.mem_flatMap] at hc
  obtain ⟨a, ha, hc⟩ := hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hua, hsa, hca, hra⟩ := hU a ha
  obtain ⟨hub, hsb, hcb, hrb⟩ := hV b hb
  refine ⟨csp_unit hua hub, csp_atSites hsa hsb, ?_, ?_⟩
  · have h1 := Finset.card_union_le a.offsets b.offsets
    show (a.offsets ∪ b.offsets).card ≤ k + l
    omega
  · intro x hx
    have hx' : x ∈ a.offsets ∪ b.offsets := hx
    rcases Finset.mem_union.1 hx' with h | h
    · exact hra x h
    · exact hrb x h

private theorem mass_nonneg_csp (F : Form d L) : 0 ≤ F.mass :=
  List.sum_nonneg fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg _

public theorem csProduct : Parisi.csProductStatement := by
  unfold Parisi.csProductStatement Parisi.ColumnSwap.Rep
  intro d L n R k l a b G H hG hH
  obtain ⟨U, hU, hUk, hUa, hUG⟩ := hG
  obtain ⟨V, hV, hVl, hVb, hVH⟩ := hH
  refine ⟨pForm k l U V, pForm_valid hU hV hUk hVl, le_rfl, ?_, ?_⟩
  · rw [pForm_mass]
    exact mul_le_mul hUa hVb (mass_nonneg_csp V) (le_trans (mass_nonneg_csp U) hUa)
  · rw [pForm_value, hUG, hVH]

end Parisi.ColumnSwap.Proofs
