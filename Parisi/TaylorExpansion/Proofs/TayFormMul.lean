module
public import Parisi.TaylorExpansion.Statements.Forms

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private def tfmAtom (a b : Atom d L) : Atom d L :=
  { scalar := a.scalar * b.scalar
    offsets := a.offsets ∪ b.offsets
    test := fun σ => a.test σ * b.test σ }

private def tfmForm (F G : Form d L) : Form d L :=
  { width := F.width + G.width
    atoms := F.atoms.flatMap fun a => G.atoms.map (tfmAtom a) }

private theorem tfmMassNonneg (F : Form d L) : 0 ≤ F.mass := by
  unfold Form.mass
  apply List.sum_nonneg
  intro r hr
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hr
  exact abs_nonneg _

private theorem tfmInnerMass (a : Atom d L) (G : Form d L) :
    ((G.atoms.map (tfmAtom a)).map (fun c => |c.scalar|)).sum = |a.scalar| * G.mass := by
  have key : ∀ b : Atom d L, |(tfmAtom a b).scalar| = |a.scalar| * |b.scalar| := by
    intro b
    simp only [tfmAtom]
    exact abs_mul _ _
  simp only [List.map_map, Function.comp_def, key]
  simp [Form.mass, List.sum_map_mul_left]

private theorem tfmMassFlat (l : List (Atom d L)) (G : Form d L) :
    ((l.flatMap fun a => G.atoms.map (tfmAtom a)).map (fun c => |c.scalar|)).sum
      = ((l.map fun a => |a.scalar|)).sum * G.mass := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih, tfmInnerMass, add_mul]

private theorem tfmInnerValue (a : Atom d L) (G : Form d L) (σ : Config d L) (x : Torus d L) :
    ((G.atoms.map (tfmAtom a)).map (fun c => c.scalar * c.test (move σ x))).sum
      = (a.scalar * a.test (move σ x)) * G.value σ x := by
  have key : ∀ b : Atom d L, (tfmAtom a b).scalar * (tfmAtom a b).test (move σ x)
      = (a.scalar * a.test (move σ x)) * (b.scalar * b.test (move σ x)) := by
    intro b
    simp only [tfmAtom]
    ring
  simp only [List.map_map, Function.comp_def, key]
  simp [Form.value, List.sum_map_mul_left]

private theorem tfmValueFlat (l : List (Atom d L)) (G : Form d L) (σ : Config d L)
    (x : Torus d L) :
    ((l.flatMap fun a => G.atoms.map (tfmAtom a)).map
        (fun c => c.scalar * c.test (move σ x))).sum
      = ((l.map fun a => a.scalar * a.test (move σ x))).sum * G.value σ x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih, tfmInnerValue, add_mul]

private theorem tfmMass (F G : Form d L) : (tfmForm F G).mass = F.mass * G.mass :=
  tfmMassFlat F.atoms G

private theorem tfmValue (F G : Form d L) :
    (tfmForm F G).value = fun σ x => F.value σ x * G.value σ x := by
  funext σ x
  exact tfmValueFlat F.atoms G σ x

private theorem tfmValid {F G : Form d L} {n R : ℕ} (hF : F.Valid n R) (hG : G.Valid n R) :
    (tfmForm F G).Valid n R := by
  intro a ha
  obtain ⟨a1, ha1, hmem⟩ := List.mem_flatMap.1 ha
  obtain ⟨b1, hb1, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨u1, s1, w1, r1⟩ := hF a1 ha1
  obtain ⟨u2, s2, w2, r2⟩ := hG b1 hb1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    show |a1.test σ * b1.test σ| ≤ 1
    rw [abs_mul]
    nlinarith [u1 σ, u2 σ, abs_nonneg (a1.test σ), abs_nonneg (b1.test σ)]
  · intro σ τ h
    show a1.test σ * b1.test σ = a1.test τ * b1.test τ
    rw [s1 σ τ (fun i hi x hx => h i hi x (Finset.mem_union_left _ hx)),
      s2 σ τ (fun i hi x hx => h i hi x (Finset.mem_union_right _ hx))]
  · show (a1.offsets ∪ b1.offsets).card ≤ F.width + G.width
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add w1 w2)
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    exacts [r1 x h, r2 x h]

public theorem TayFormMul : Parisi.TayFormMulStatement := by
  intro d L n v w R c e f g hf hg
  unfold Parisi.tayRep at hf hg ⊢
  obtain ⟨F, hF, hFw, hFm, hFv⟩ := hf
  obtain ⟨G, hG, hGw, hGm, hGv⟩ := hg
  subst hFv hGv
  refine ⟨tfmForm F G, tfmValid hF hG, Nat.add_le_add hFw hGw, ?_, tfmValue F G⟩
  rw [tfmMass]
  exact mul_le_mul hFm hGm (tfmMassNonneg G) ((tfmMassNonneg F).trans hFm)

end Parisi.TaylorExpansion.Proofs
