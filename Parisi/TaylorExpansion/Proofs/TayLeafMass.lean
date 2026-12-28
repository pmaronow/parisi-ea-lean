module
public import Parisi.TaylorExpansion.Statements.Expectation

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Cascade MeasureTheory

private lemma measurable_jump_pair (a b : ℕ) :
    Measurable fun e : Cloud =>
      (if b < (e a).1 then ENNReal.ofReal (max ((e a).2 b) 0) else 0 : ENNReal) := by
  have h1 : Measurable fun e : Cloud => (e a).1 :=
    measurable_fst.comp (measurable_pi_apply a)
  have h2 : Measurable fun e : Cloud => (e a).2 b :=
    (measurable_pi_apply b).comp (measurable_snd.comp (measurable_pi_apply a))
  have hset : MeasurableSet {e : Cloud | b < (e a).1} :=
    measurableSet_lt measurable_const h1
  exact Measurable.ite hset
    (Measurable.ennreal_ofReal (Measurable.max h2 measurable_const)) measurable_const

private lemma measurable_jump (j : ℕ) : Measurable fun e : Cloud => jump e j :=
  measurable_jump_pair (Nat.unpair j).1 (Nat.unpair j).2

private lemma measurable_factor {r : ℕ} (α : Branches r) (i : Fin r) :
    Measurable fun ω : Forest r => jump (ω i (parentPath α i)) (α i) :=
  (measurable_jump (α i)).comp
    ((measurable_pi_apply (parentPath α i)).comp (measurable_pi_apply i))

private lemma measurable_tsum_ennreal {ι X : Type} [Countable ι] [MeasurableSpace X]
    (f : ι → X → ENNReal) (h : ∀ i, Measurable (f i)) :
    Measurable fun x => ∑' i, f i x := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact .iSup fun s => s.measurable_fun_sum fun i _ => h i

private lemma measurable_leafMass {r : ℕ} (m : Fin r → ℝ) (α : Branches r) :
    Measurable fun ω : Forest r => leafMass m ω α := by
  unfold leafMass
  exact Finset.measurable_fun_prod Finset.univ fun i _ => measurable_factor α i

private lemma measurable_totalMass {r : ℕ} (m : Fin r → ℝ) :
    Measurable (totalMass m : Forest r → ENNReal) := by
  unfold totalMass
  exact measurable_tsum_ennreal (fun α : Branches r => fun ω : Forest r => leafMass m ω α)
    fun α => measurable_leafMass m α

public theorem TayLeafMass : Parisi.TayLeafMassStatement := by
  unfold Parisi.TayLeafMassStatement
  intro r m
  exact ⟨fun α => measurable_leafMass m α, measurable_totalMass m⟩

end Parisi.TaylorExpansion.Proofs
