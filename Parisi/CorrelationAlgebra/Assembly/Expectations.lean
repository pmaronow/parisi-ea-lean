module
public import Parisi.CorrelationAlgebra.Statements.Expectations

public section
namespace Parisi
open MeasureTheory Parisi.Contracts Parisi.Main

theorem corrAlgTable_of_restriction
    (hr : corrAlgRestrictionStatement) : corrAlgTableStatement := by
  intro V _ _ A G
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · simpa only [integral_const, probReal_univ, one_smul, mul_one] using
      (hr V A G (fun _ => 1)).2.symm
  · exact (hr V A G (fun t => sign (t i))).2.symm
  · exact (hr V A G (fun t => sign (t i) * sign (t j))).2.symm

theorem corrAlgLift_of_replicas (hr : ReplicasStatement) : corrAlgLiftStatement := by
  intro V _ _ A i j c
  obtain ⟨hc, he⟩ := hr.2.2.1 V A 4 (corrAlgTest c i j)
  have heq : (fun G : Law (Spin V) => corrAlgInner G i.val j.val c) =
      finiteSpinTest A 4 (corrAlgTest c i j) := by
    funext G
    rw [he G]
    cases c <;> rfl
  refine ⟨heq.symm ▸ hc, fun G => (congrFun heq G).trans ?_⟩
  unfold finiteSpinTest corrAlgFiniteMixed
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem corrAlgFixed_of_table_lift (ht : corrAlgTableStatement) (hl : corrAlgLiftStatement)
    (hm : corrAlgFiniteMomentsStatement) (hc : corrAlgFiniteConnectedStatement) :
    corrAlgFixedStatement := by
  intro V _ x y
  classical
  let A : Finset V := {x, y}
  let i : A := ⟨x, by simp [A]⟩
  let j : A := ⟨y, by simp [A]⟩
  change (∀ c, Continuous (fun G => corrAlgInner G i.val j.val c) ∧
    ∀ G, corrAlgInner G i.val j.val c =
      corrAlgValue c (twoPoint G i.val j.val) (corrAlgMean G i.val) (corrAlgMean G j.val)) ∧
    ∀ G, truncated G i.val j.val ^ 2 =
      corrAlgInner G i.val j.val .same - 2 * corrAlgInner G i.val j.val .share +
        corrAlgInner G i.val j.val .separate
  constructor
  · intro c
    refine ⟨(hl V A i j c).1, fun G => ?_⟩
    obtain ⟨hw, hs, hp⟩ := ht V A G
    rw [(hl V A i j c).2 G, hm A _ hw c i j, hp i j, hs i, hs j]
  · intro G
    obtain ⟨hw, hs, hp⟩ := ht V A G
    rw [(hl V A i j .same).2 G, (hl V A i j .share).2 G, (hl V A i j .separate).2 G,
      ← hc A _ hw i j, hp i j, hs i, hs j]
    rfl

theorem corrAlgIntegrable_of_fixed (hf : corrAlgFixedStatement)
    (ht : corrAlgReplicaTestStatement) (hp : corrAlgPolynomialStatement) :
    corrAlgIntegrableStatement := by
  intro V _ P x y c
  have hm : Measurable (fun G : Law (Spin V) => corrAlgInner G x y c) := by
    rw [funext ((hf V x y).1 c).2]
    exact hp V x y c
  have hi := (ht V x y c).2
  refine ⟨fun G => (hi G).1, hm, Integrable.of_mem_Icc (-1) 1 hm.aemeasurable ?_⟩
  exact ae_of_all _ fun G => abs_le.mp (hi G).2

theorem corrAlgAveraged_of_fixed (hf : corrAlgFixedStatement)
    (hi : corrAlgIntegrableStatement) : corrAlgAveragedStatement := by
  intro V _ P x y
  have hs : (fun G : Law (Spin V) => twoPoint G x y ^ 2) =
      (fun G => corrAlgInner G x y .same) := funext fun G => (((hf V x y).1 .same).2 G).symm
  have hc := funext (hf V x y).2
  have h₀ := (hi V P x y .same).2.2
  have h₁ := (hi V P x y .share).2.2.const_mul (2 : ℝ)
  have h₂ := (hi V P x y .separate).2.2
  have h₀₁ : Integrable (fun G => corrAlgInner G x y .same -
      2 * corrAlgInner G x y .share) P.toMeasure := h₀.sub h₁
  unfold corrSq
  rw [hs, hc]
  refine ⟨h₀, h₀₁.add h₂, rfl, ?_⟩
  rw [integral_add h₀₁ h₂, integral_sub h₀ h₁, integral_const_mul]
  rfl

end Parisi
