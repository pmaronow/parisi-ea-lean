module
public import Parisi.OddIteration.Statements.Ends

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private def pairAtom (a b : Atom d L) : Atom d L :=
  ⟨a.scalar * b.scalar, a.offsets ∪ b.offsets, fun σ => a.test σ * b.test σ⟩

private def pairForm (H K : Form d L) : Form d L :=
  ⟨H.width + K.width, H.atoms.flatMap fun a => K.atoms.map (pairAtom a)⟩

private theorem sum_pairs_value (As Bs : List (Atom d L)) (m : Config d L) :
    ((As.flatMap fun a => Bs.map (pairAtom a)).map fun c => c.scalar * c.test m).sum =
      ((As.map fun a => a.scalar * a.test m).sum) *
        ((Bs.map fun b => b.scalar * b.test m).sum) := by
  induction As with
  | nil => simp
  | cons a As ih =>
    have key : ∀ b : Atom d L, (pairAtom a b).scalar * (pairAtom a b).test m =
        a.scalar * a.test m * (b.scalar * b.test m) := by
      intro b
      simp only [pairAtom]
      ring
    have h2 : ((Bs.map (pairAtom a)).map fun c => c.scalar * c.test m) =
        Bs.map fun b => a.scalar * a.test m * (b.scalar * b.test m) := by
      rw [List.map_map]
      exact List.map_congr_left fun b _ => key b
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, h2,
      List.sum_map_mul_left]
    simp only [List.map_cons, List.sum_cons, add_mul]

private theorem sum_pairs_mass (As Bs : List (Atom d L)) :
    ((As.flatMap fun a => Bs.map (pairAtom a)).map fun c => |c.scalar|).sum =
      ((As.map fun a => |a.scalar|).sum) * ((Bs.map fun b => |b.scalar|).sum) := by
  induction As with
  | nil => simp
  | cons a As ih =>
    have h2 : ((Bs.map (pairAtom a)).map fun c => |c.scalar|) =
        Bs.map fun b => |a.scalar| * |b.scalar| := by
      rw [List.map_map]
      exact List.map_congr_left fun b _ => abs_mul _ _
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, h2,
      List.sum_map_mul_left]
    simp only [List.map_cons, List.sum_cons, add_mul]

private theorem mul_le_one_of_le (a b : ℝ) (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

private theorem sum_abs_nonneg (As : List (Atom d L)) :
    0 ≤ (As.map fun a => |a.scalar|).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg _

private theorem value_pair (H K : Form d L) (σ : Config d L) (x : Torus d L) :
    (pairForm H K).value σ x = H.value σ x * K.value σ x :=
  sum_pairs_value H.atoms K.atoms (move σ x)

private theorem mass_pair (H K : Form d L) (hH : H.mass ≤ 1) (hK : K.mass ≤ 1) :
    (pairForm H K).mass ≤ 1 := by
  simp only [Form.mass, pairForm]
  rw [sum_pairs_mass]
  exact mul_le_one_of_le _ _ hH (sum_abs_nonneg K.atoms) hK

private theorem valid_pair (H K : Form d L) (n R : ℕ) (hH : H.Valid n R)
    (hK : K.Valid n R) : (pairForm H K).Valid n R := by
  intro c hc
  have hc' : c ∈ H.atoms.flatMap fun a => K.atoms.map (pairAtom a) := hc
  obtain ⟨a, ha, hc''⟩ := List.mem_flatMap.1 hc'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc''
  obtain ⟨ua, Aa, ca, ra⟩ := hH a ha
  obtain ⟨ub, Ab, cb, rb⟩ := hK b hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    show |a.test σ * b.test σ| ≤ 1
    rw [abs_mul]
    exact mul_le_one_of_le _ _ (ua σ) (abs_nonneg _) (ub σ)
  · intro σ τ hστ
    show a.test σ * b.test σ = a.test τ * b.test τ
    rw [Aa σ τ (fun i hi x hx => hστ i hi x (Finset.mem_union_left _ hx)),
      Ab σ τ (fun i hi x hx => hστ i hi x (Finset.mem_union_right _ hx))]
  · show (a.offsets ∪ b.offsets).card ≤ H.width + K.width
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ca cb)
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ra x h
    · exact rb x h

public theorem OiEProduct : Parisi.oiEProductStatement := by
  unfold Parisi.oiEProductStatement
  intro d L H K n R hH hK
  obtain ⟨hHv, hHm⟩ := hH
  obtain ⟨hKv, hKm⟩ := hK
  exact ⟨pairForm H K, ⟨valid_pair H K n R hHv hKv, mass_pair H K hHm hKm⟩, rfl,
    fun σ x => value_pair H K σ x⟩

end Parisi.OddIteration.Proofs
