module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open MeasureTheory Parisi.Local

private lemma lin_single_left {I : Type} [Fintype I] [DecidableEq I] (a : ℝ) (i : I)
    (w : I → ℝ) : lin (Pi.single i a) w = a * w i := by
  simp [lin, Pi.single_apply]

private lemma signChange_involutive {I : Type} (c : I → ℝ) (hc : ∀ i, c i ^ 2 = 1) :
    Function.Involutive (fun (z : I → ℝ) (i : I) => c i * z i) := by
  intro z
  funext i
  show c i * (c i * z i) = z i
  linear_combination z i * hc i

private lemma signChange_measurable {I : Type} (c : I → ℝ) :
    Measurable (fun (z : I → ℝ) (i : I) => c i * z i) :=
  measurable_pi_iff.mpr (fun i => measurable_const.mul (measurable_pi_apply i))

private lemma signRows_gram {I : Type} [Fintype I] [DecidableEq I] (c : I → ℝ)
    (hc : ∀ i, c i ^ 2 = 1) (i j : I) :
    lin (Pi.single i (c i)) (Pi.single j (c j)) = lin (Pi.single i (1 : ℝ)) (Pi.single j 1) := by
  by_cases h : i = j
  · subst h
    simp only [lin_single_left, Pi.single_eq_same]
    linear_combination hc i
  · simp [lin_single_left, h]

private lemma signChange_preserves {I : Type} [Fintype I] [DecidableEq I]
    (hg : Parisi.Contracts.GaussianStatement) (c : I → ℝ) (hc : ∀ i, c i ^ 2 = 1) :
    Parisi.auxPathProjPreserves (fun (z : I → ℝ) (i : I) => c i * z i) := by
  have hG : (Parisi.iid I).map (fun z i => lin (Pi.single i (c i)) z) =
      (Parisi.iid I).map (fun z i => lin (Pi.single i (1 : ℝ)) z) :=
    hg.2.2.2.2 I I I (fun i => Pi.single i (c i)) (fun i => Pi.single i 1)
      (fun i j => signRows_gram c hc i j)
  have hG2 : (Parisi.iid I).map (fun (z : I → ℝ) (i : I) => c i * z i) =
      (Parisi.iid I).map (fun (z : I → ℝ) (i : I) => z i) := by
    simpa only [lin_single_left, one_mul] using hG
  have hmeasure : (Parisi.iid I).toMeasure.map (fun (z : I → ℝ) (i : I) => c i * z i) =
      (Parisi.iid I).toMeasure := by
    have h1 := congrArg ProbabilityMeasure.toMeasure hG2
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at h1
    rw [h1]
    exact Measure.map_id
  exact ⟨(MeasurableEquiv.ofInvolutive _ (signChange_involutive c hc)
      (signChange_measurable c)).measurableEmbedding,
    ⟨signChange_measurable c, hmeasure⟩⟩

public theorem auxPathProjSigned : Parisi.auxPathProjSignedStatement := by
  unfold Parisi.auxPathProjSignedStatement
  intro hg I _ c hc
  classical
  exact signChange_preserves hg c hc

end Parisi.AuxPath.Proofs
