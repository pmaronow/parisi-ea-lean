module
public import Parisi.SwapRemainder.Statements.OddTail

public section
namespace Parisi
open Spatial

theorem sROddTail_of_estimates (ha : SROddMeanStatement) (hf : SROddSupportStatement)
    (hnorm : SROddNormStatement) (hg : SROddGapStatement) (hr : SROddRowsStatement)
    (ho : SROddOscStatement) (hs : SROddScaleStatement) : SROddTailStatement := by
  intro p C d L i hC law lin tools tail N m n v R b s h F hF
  obtain ⟨hM, bound⟩ := tools.2.1 N m n v R b s h
  obtain ⟨hm, hn, _, hne, _, hR, hOK, _, _, hanti, _⟩ := h
  obtain ⟨hψ, unitψ⟩ := tools.1 N.input n (2*R) hOK.2.1
  obtain ⟨htest, hU, hW⟩ := hf d L n N F b s hF hψ hM
  have heq :
      mean (fun x => ∑ y, taylorTail p i m (y+b) s (interaction N F x y)) =
      mean (fun y => taylorTail p i m (y+b) s (fun σ => sROddU N F σ y)) := by
    unfold mean
    rw [Finset.sum_comm]
    exact congrArg (fun z : ℝ => z / Fintype.card (Torus d L)) (Finset.sum_congr rfl
      (fun y _ => (lin m n (y+b) s hm hn hne (fun x => interaction N F x y)
        (fun x => htest x y)).symm))
  rw [heq]
  have norm := fun σ => hnorm d L N F b s σ _ _ (unitψ σ)
    (tools.2.2.1 _ _ (bound σ).1) (tools.2.2.1 _ _ (bound σ).2.1)
  have base := bound (fun _ _ => true)
  have hu := tools.2.2.2 n _ _ _ hU hF base.1.1 (fun σ => (norm σ).1)
  have hw := tools.2.2.2 n _ _ _ hW hF base.2.1.1 (fun σ => (norm σ).2)
  obtain ⟨hosc, gap⟩ := ho p d L i law.1 (ha p d L i law.1) n _ _ F b s _
    hU hW hF base.2.2.1 (fun σ =>
      (hg d L N F b s σ hanti (unitψ σ)).trans (hr d L _ F b s σ _ (bound σ).2.2))
  exact hs p C d L i F m n (len N.chain) R s _ _ _ _ hC hm hR base.1.1 base.2.2.1
    hosc hu hw gap (tail m n b s hm hn hne _ _ hU hW)

end Parisi
