module
public import Parisi.WindowCoupling.Statements.Labels

public section
open MeasureTheory
namespace Parisi
open Contracts Main

theorem wcPairLaw_of_bound_integrable_projection (hb : WCPairBoundStatement)
    (ha : WCAverageIntegrableStatement) (hp : WCPairProjectionStatement) :
    WCPairLawStatement := by
  intro hr V _ P F i j
  obtain ⟨hm, C, hC⟩ := hb V F i j
  refine ⟨ha V (hr.1 (Spin V)).1 P _ hm C hC, ?_⟩
  intro hij
  let e : Fin 2 → ℕ := fun r => if r.val = 0 then i else j
  have he : Function.Injective e := by
    intro a b hab
    unfold e at hab
    split_ifs at hab <;> omega
  unfold average
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro G
  have hmarg := (hr.1 (Spin V)).2 G 2
  exact (hp V G e (hmarg e he) F).2.2.trans
    (hp V G Fin.val (hmarg Fin.val Fin.val_injective) F).2.2.symm

theorem wcLabels_of_pairLaw_diagonal (hp : WCPairLawStatement)
    (hd : WCWindowDiagonalStatement) : WCLabelsStatement := by
  intro hr p d L A x i j
  let F := fun s t : Spin (Torus d L) =>
    let σ : ℕ → Spin (Torus d L) := fun n => if n = 0 then s else t
    ((window A σ 0 1).val - (window (neighbors x) σ 0 1).val)^2
  have h := hp hr _ (finite p d L) F i j
  refine ⟨h.1, ?_, ?_, h.2⟩
  · exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  · intro hij
    subst j
    have hdiag (B : Window (Torus d L)) :=
      hd _ B (hr.2.2.2.1 _ B).2.2.2
    simp only [centerError, average, hdiag, sub_self, sq, zero_mul, integral_zero]

end Parisi
