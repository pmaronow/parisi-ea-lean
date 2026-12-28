module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

open scoped Classical

private def prodAtom {d : Parisi.Dim} {L : Parisi.Side}
    (A B : Parisi.Spatial.Atom d L) : Parisi.Spatial.Atom d L where
  scalar := A.scalar * B.scalar
  offsets := A.offsets ∪ B.offsets
  test := fun σ => A.test σ * B.test σ

private def prodForm {d : Parisi.Dim} {L : Parisi.Side}
    (F H : Parisi.Spatial.Form d L) : Parisi.Spatial.Form d L where
  width := F.width + H.width
  atoms := F.atoms.flatMap (fun A => H.atoms.map (fun B => prodAtom A B))

private theorem sum_flatMap_map {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_mul_lists {α β : Type} (l1 : List α) (l2 : List β) (f : α → ℝ)
    (g : β → ℝ) :
    (l1.map fun A => (l2.map fun B => f A * g B).sum).sum
      = (l1.map f).sum * (l2.map g).sum := by
  induction l1 with
  | nil => simp
  | cons A l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, List.sum_map_mul_left]
    ring

private theorem value_inner {d : Parisi.Dim} {L : Parisi.Side}
    (A : Parisi.Spatial.Atom d L) (x : Parisi.Spatial.Config d L)
    (l : List (Parisi.Spatial.Atom d L)) :
    ((l.map (prodAtom A)).map (fun a => a.scalar * a.test x)).sum
      = (A.scalar * A.test x) * (l.map (fun B => B.scalar * B.test x)).sum := by
  induction l with
  | nil => simp
  | cons B l ih =>
    simp only [List.map_cons, List.sum_cons, ih, prodAtom]
    ring

private theorem mass_inner {d : Parisi.Dim} {L : Parisi.Side}
    (A : Parisi.Spatial.Atom d L) (l : List (Parisi.Spatial.Atom d L)) :
    ((l.map (prodAtom A)).map (fun a => |a.scalar|)).sum
      = (l.map (fun B => |A.scalar| * |B.scalar|)).sum := by
  induction l with
  | nil => simp
  | cons B l ih =>
    simp only [List.map_cons, List.sum_cons, ih, prodAtom, abs_mul]

private theorem value_prod {d : Parisi.Dim} {L : Parisi.Side}
    (F H : Parisi.Spatial.Form d L) (σ : Parisi.Spatial.Config d L) :
    (prodForm F H).value σ 0 = F.value σ 0 * H.value σ 0 := by
  show ((F.atoms.flatMap fun A => H.atoms.map (prodAtom A)).map
      (fun a => a.scalar * a.test (Parisi.Spatial.move σ 0))).sum
    = (F.atoms.map (fun a => a.scalar * a.test (Parisi.Spatial.move σ 0))).sum
      * (H.atoms.map (fun a => a.scalar * a.test (Parisi.Spatial.move σ 0))).sum
  rw [sum_flatMap_map]
  simp only [value_inner]
  rw [List.sum_map_mul_right]

private theorem mass_prod {d : Parisi.Dim} {L : Parisi.Side}
    (F H : Parisi.Spatial.Form d L) :
    (prodForm F H).mass = F.mass * H.mass := by
  show ((F.atoms.flatMap fun A => H.atoms.map (prodAtom A)).map
      (fun a => |a.scalar|)).sum
    = (F.atoms.map (fun a => |a.scalar|)).sum * (H.atoms.map (fun a => |a.scalar|)).sum
  rw [sum_flatMap_map]
  simp only [mass_inner]
  exact sum_mul_lists F.atoms H.atoms (fun a => |a.scalar|) (fun b => |b.scalar|)

private theorem mass_nonneg {d : Parisi.Dim} {L : Parisi.Side}
    (F : Parisi.Spatial.Form d L) : 0 ≤ F.mass := by
  show 0 ≤ (F.atoms.map (fun a => |a.scalar|)).sum
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

private theorem valid_prod {d : Parisi.Dim} {L : Parisi.Side} {n R : ℕ}
    {F H : Parisi.Spatial.Form d L} (hF : F.Valid n R) (hH : H.Valid n R) :
    (prodForm F H).Valid n R := by
  unfold Parisi.Spatial.Form.Valid at hF hH ⊢
  intro P hP
  have hP' : P ∈ F.atoms.flatMap (fun A => H.atoms.map (prodAtom A)) := hP
  obtain ⟨A, hA, hP''⟩ := List.mem_flatMap.mp hP'
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hP''
  obtain ⟨hAu, hAs, hAc, hAr⟩ := hF A hA
  obtain ⟨hBu, hBs, hBc, hBr⟩ := hH B hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    have h1 : |A.test σ| ≤ 1 := hAu σ
    have h2 : |B.test σ| ≤ 1 := hBu σ
    show |A.test σ * B.test σ| ≤ 1
    rw [abs_mul]
    nlinarith [abs_nonneg (A.test σ), abs_nonneg (B.test σ)]
  · intro σ τ h
    have e1 : A.test σ = A.test τ :=
      hAs σ τ (fun i hi x hx => h i hi x (Finset.mem_union_left _ hx))
    have e2 : B.test σ = B.test τ :=
      hBs σ τ (fun i hi x hx => h i hi x (Finset.mem_union_right _ hx))
    show A.test σ * B.test σ = A.test τ * B.test τ
    rw [e1, e2]
  · show (A.offsets ∪ B.offsets).card ≤ F.width + H.width
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hAc hBc)
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hAr x h
    · exact hBr x h

public theorem CRRepMul : Parisi.CRRepMulStatement := by
  intro d L n v w' R F G a b hF hG
  unfold Parisi.crRep at hF hG ⊢
  obtain ⟨Gf, hGv, hGw, hGm, hGval⟩ := hF
  obtain ⟨Hf, hHv, hHw, hHm, hHval⟩ := hG
  refine ⟨prodForm Gf Hf, valid_prod hGv hHv, ?_, ?_, ?_⟩
  · show Gf.width + Hf.width ≤ v + w'
    exact Nat.add_le_add hGw hHw
  · rw [mass_prod]
    exact mul_le_mul hGm hHm (mass_nonneg Hf) ((mass_nonneg Gf).trans hGm)
  · intro σ
    rw [value_prod, hGval, hHval]

end Parisi.ComparisonRecursion.Proofs
