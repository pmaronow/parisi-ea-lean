module
public import Parisi.GuerraFinite.Statements.Bonds

namespace Parisi.GuerraFinite.Proofs

open Parisi

private lemma gfRow_lin_eq (V : Type) [Fintype V] [DecidableEq V] (p : Parameters)
    (σ : Spin V) (z : Edge V → ℝ) (u : Unit → ℝ) :
    Local.lin (gfBondRow p σ) (gfPack z u) =
      (∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * z e * edgeSign σ e) + gfDiag p u := by
  unfold Local.lin
  rw [Fintype.sum_sum_type]
  simp only [gfBondRow, gfPack, gfDiag, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  have hs : ∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * edgeSign σ e * z e =
      ∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * z e * edgeSign σ e :=
    Finset.sum_congr rfl (fun e _ => by ring)
  rw [hs]

private lemma gfPartition_shift (V : Type) [Fintype V] [DecidableEq V] (p : Parameters)
    (h : V → ℝ) (z : Edge V → ℝ) (u : Unit → ℝ) :
    partition (fun σ : Spin V => Local.lin (gfBondRow p σ) (gfPack z u) + gfField h σ) =
      partition (fun σ : Spin V =>
        (∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * z e * edgeSign σ e) + gfField h σ)
        * Real.exp (gfDiag p u) := by
  unfold partition
  dsimp only
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [gfRow_lin_eq V p σ z u, ← Real.exp_add]
  congr 1
  ring

private lemma gfPartition_pos (V : Type) [Fintype V] [DecidableEq V] (p : Parameters)
    (h : V → ℝ) (z : Edge V → ℝ) :
    0 < partition (fun σ : Spin V =>
      (∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * z e * edgeSign σ e) + gfField h σ) := by
  have : Nonempty (Spin V) := ⟨fun _ => true⟩
  unfold partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty

public theorem GFShiftPoint : Parisi.GFShiftPointStatement := by
  intro V _ _ p h z u
  unfold gfSk gfOld
  rw [gfPartition_shift V p h z u, Real.log_mul (gfPartition_pos V p h z).ne'
    (Real.exp_pos _).ne', Real.log_exp]

end Parisi.GuerraFinite.Proofs
