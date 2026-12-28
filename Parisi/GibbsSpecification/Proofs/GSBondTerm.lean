module
public import Parisi.GibbsSpecification.Statements.Energy

namespace Parisi.GibbsSpecification.Proofs

open Parisi

private theorem spin_mul_of_sym2_eq {V : Type} (σ : Spin V) (u v x y : V)
    (h : Sym2.mk u v = Sym2.mk x y) :
    SpinGlass.spin σ u * SpinGlass.spin σ v = sign (σ x) * sign (σ y) := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [mul_comm]
    rfl

private theorem gsPad_gsBond {d : Dim} {V : Type} [AddCommGroup V] {e : Axis d → V}
    (p : Parameters) (ω : Disorder d V) (h : gsDirections e) (x : V) (i : Axis d) :
    gsPad p e ω (.inl (gsBond e h x i)) = coupling p d * ω x (some i) :=
  h.2.2.extend_apply (fun a => coupling p d * ω a.1 (some a.2)) (fun _ => 0) (x, i)

private theorem gsBond_term {d : Dim} {V : Type} [AddCommGroup V] {e : Axis d → V}
    (p : Parameters) (ω : Disorder d V) (σ : Spin V) (h : gsDirections e) (x : V) (i : Axis d) :
    gsTerm (gsPad p e ω) σ (gsBond e h x i) =
      coupling p d * ω x (some i) * sign (σ x) * sign (σ (x + e i)) := by
  have hq : Quot.mk _ (gsBond e h x i).val.out = (gsBond e h x i).val :=
    Quot.out_eq _
  have hs : Sym2.mk ((gsBond e h x i).val.out.1) ((gsBond e h x i).val.out.2) =
      Sym2.mk x (x + e i) := hq
  have hp := spin_mul_of_sym2_eq σ _ _ x (x + e i) hs
  rw [gsTerm, gsPad_gsBond p ω h x i]
  linear_combination (coupling p d * ω x (some i)) * hp

public theorem GSBondTerm : Parisi.GSBondTermStatement := by
  intro p d V _ e h ω σ x i
  exact gsBond_term p ω σ h x i

end Parisi.GibbsSpecification.Proofs
