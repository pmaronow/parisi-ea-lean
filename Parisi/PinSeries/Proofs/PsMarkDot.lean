module
public import Parisi.PinSeries.Statements.Limit

namespace Parisi.PinSeries.Proofs

open Parisi Parisi.Spatial Parisi.Cascade

variable {d : Dim} {L : Side}

private lemma sum_subtype_ite_mul {ι : Type} [DecidableEq ι] (S : Finset ι) (c : ι) (hc : c ∈ S)
    (K : ℝ) (g : ι → ℝ) :
    ∑ p : ↥S, (if p.val = c then K else 0) * g p.val = K * g c := by
  rw [Fintype.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro p hp
    have hne : p.val ≠ c := fun h => hp (Subtype.ext h)
    simp [hne]

private lemma child_mem_prefixes (d : Dim) (r : ℕ) (j : Fin (depth d))
    (α : PsLeaf d r) : child α.val j ∈ psPrefixes d r j :=
  Finset.mem_image_of_mem (fun l => child l j) α.2

private lemma leafField_apply (τ : Tree d L) (α : Leaves d) (x : Torus d L) :
    leafField τ α x = Real.sqrt (delta d) *
      ∑ j : Fin (depth d), τ.2 j (child α j) x := by
  simp [leafField, pathAt, pathMarks]

private lemma lhs_expand (i : System) (σ : PsSpin d L) (r : ℕ) (α : PsLeaf d r)
    (ω : Env d L) :
    Parisi.Local.lin (psMarkRow i (σ, α)) (psProjection r ω.2.2) =
      ∑ j : Fin (depth d), ∑ x : Torus d L,
        amp d L i ∅ x * Real.sqrt (delta d) * sign (σ x) * ω.2.2 j (child α.val j) x := by
  unfold Parisi.Local.lin psMarkRow psProjection
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact sum_subtype_ite_mul (psPrefixes d r j) (child α.val j) (child_mem_prefixes d r j α)
    (amp d L i ∅ x * Real.sqrt (delta d) * sign (σ x)) (fun c => ω.2.2 j c x)

private lemma rhs_expand (i : System) (σ : PsSpin d L) (r : ℕ) (α : PsLeaf d r)
    (ω : Env d L) :
    twist (amp d L i ∅) (leafField ω.2 α.val) σ =
      ∑ j : Fin (depth d), ∑ x : Torus d L,
        amp d L i ∅ x * Real.sqrt (delta d) * sign (σ x) * ω.2.2 j (child α.val j) x := by
  unfold twist
  simp only [leafField_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

public theorem PsMarkDot : Parisi.PsMarkDotStatement := by
  unfold Parisi.PsMarkDotStatement
  intro d L r i ω σ α
  rw [lhs_expand, rhs_expand]

end Parisi.PinSeries.Proofs
