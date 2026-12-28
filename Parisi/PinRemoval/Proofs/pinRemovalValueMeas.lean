module
public import Parisi.PinRemoval.Statements.Cut

namespace Parisi.PinRemoval.Proofs

open MeasureTheory
open scoped Classical
open Parisi.Spatial Parisi.PinRemoval

section Helpers

variable {Ω U : Type} [MeasurableSpace Ω] [Fintype U]

private lemma measurable_normed_apply (q : Ω → U → ℝ) (hq : ∀ u, Measurable fun ω => q ω u)
    (u : U) : Measurable fun ω => normed (q ω) u := by
  unfold normed
  exact (hq u).div (Finset.measurable_fun_sum Finset.univ fun v _ => hq v)

private lemma measurable_joint_normed {n : ℕ} (q : Ω → U → ℝ)
    (hq : ∀ u, Measurable fun ω => q ω u) (t : Fin n → U) :
    Measurable fun ω => joint (normed (q ω)) t := by
  unfold joint
  exact Finset.measurable_fun_prod Finset.univ fun a _ => measurable_normed_apply q hq (t a)

private lemma measurable_testSum_normed {n : ℕ} (q : Ω → U → ℝ)
    (hq : ∀ u, Measurable fun ω => q ω u) (g : Ω → (Fin n → U) → ℝ)
    (hg : ∀ t, Measurable fun ω => g ω t) :
    Measurable fun ω => testSum (normed (q ω)) (g ω) := by
  unfold testSum
  exact Finset.measurable_fun_sum Finset.univ fun t _ =>
    (measurable_joint_normed q hq t).mul (hg t)

end Helpers

public theorem pinRemovalValueMeas : Parisi.pinRemovalValueMeasStatement := by
  unfold Parisi.pinRemovalValueMeasStatement
  intro p d L P B S n F hF hmass
  have hcomp : ∀ t : Fin n → Pair d L (box S),
      Measurable fun ω : Env d L => pairTest S n F ω.1 t := by
    intro t
    have hpair : Measurable fun ω : Env d L => (ω.1, fill n (fun a => (t a).1)) :=
      measurable_fst.prodMk measurable_const
    exact hF.comp hpair
  exact measurable_testSum_normed (fun ω => cutMass p P B S ω) hmass
    (fun ω t => pairTest S n F ω.1 t) hcomp

end Parisi.PinRemoval.Proofs
