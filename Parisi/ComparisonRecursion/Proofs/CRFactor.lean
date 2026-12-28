module
public import Parisi.ComparisonRecursion.Statements.Expect

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial MeasureTheory

private def crExtend {d : Dim} {L : Side} (n : ℕ)
    (g : (Finset.range n) → Spin (Torus d L)) : Config d L :=
  fun i => if h : i < n then g ⟨i, Finset.mem_range.2 h⟩ else fun _ => true

private def crTuple {d : Dim} {L : Side} (n : ℕ) (F : Test d L) :
    ((Finset.range n) → Spin (Torus d L)) → ℝ :=
  fun g => F (crExtend n g)

private lemma crExtend_restrict {d : Dim} {L : Side} (n : ℕ) (σ : Config d L)
    (i : ℕ) (hi : i < n) :
    crExtend n ((Finset.range n).restrict σ) i = σ i := by
  unfold crExtend
  split
  · rfl
  · contradiction

private lemma crFactor_eq {d : Dim} {L : Side} (n : ℕ) (F : Test d L)
    (hF : First n F) (σ : Config d L) :
    F σ = crTuple n F ((Finset.range n).restrict σ) := by
  unfold crTuple
  apply hF
  intro i hi
  exact (crExtend_restrict n σ i hi).symm

private lemma crTuple_measurable {d : Dim} {L : Side} (n : ℕ) (F : Test d L) :
    Measurable (crTuple n F) :=
  measurable_of_finite _

private lemma crRestrict_measurable {d : Dim} {L : Side} (n : ℕ) :
    Measurable (fun σ : Config d L => (Finset.range n).restrict σ) :=
  Measurable.of_eval (fun i => measurable_pi_apply (i : ℕ))

public theorem CRFactor : Parisi.CRFactorStatement := by
  unfold Parisi.CRFactorStatement
  intro d L n F hF
  have hfac : ∀ σ : Config d L, F σ = crTuple n F ((Finset.range n).restrict σ) :=
    fun σ => crFactor_eq n F hF σ
  have hmeas : Measurable F := by
    have hFeq : F = fun σ => crTuple n F ((Finset.range n).restrict σ) := funext hfac
    rw [hFeq]
    exact (crTuple_measurable n F).comp (crRestrict_measurable n)
  obtain ⟨C, hC⟩ := (Set.finite_range (fun g => |crTuple n F g|)).bddAbove
  refine ⟨⟨crTuple n F, hfac⟩, hmeas, C, fun σ => ?_⟩
  rw [hfac σ]
  exact hC (Set.mem_range_self _)

end Parisi.ComparisonRecursion.Proofs
