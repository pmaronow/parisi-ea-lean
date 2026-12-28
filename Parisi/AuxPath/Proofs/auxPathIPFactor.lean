module
public import Parisi.AuxPath.Statements.IPMark

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi.AuxPath.Proofs

variable {d : Dim} {L : Side}

private lemma pathAt_depth_eq (z : Parisi.Spatial.Path d L) (x : Parisi.Torus d L) :
    Parisi.Spatial.pathAt z (Parisi.Spatial.depth d) x =
      Real.sqrt (Parisi.Spatial.delta d) * ∑ i, z i x := by
  show Real.sqrt _ * ∑ i, (if i.val < _ then z i x else 0) = _
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

private lemma twist_root_eq (s : ℝ)
    (z : Parisi.Spatial.Path d L) (Y : Parisi.Spatial.Vec d L)
    (hY : ∀ a, Y a = s * Parisi.Spatial.pathAt z (Parisi.Spatial.depth d) a)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.Spatial.twist (fun _ => 1) Y σ =
      Parisi.Spatial.twist (fun _ => s) (Parisi.Spatial.pathAt z (Parisi.Spatial.depth d)) σ := by
  unfold Parisi.Spatial.twist
  exact Finset.sum_congr rfl fun x _ => by rw [hY x]; ring

private lemma backward_zero_eq (H : Parisi.Spin (Parisi.Torus d L) → ℝ) (s : ℝ)
    (z : Parisi.Spatial.Path d L) (Y : Parisi.Spatial.Vec d L)
    (hY : ∀ a, Y a = s * Parisi.Spatial.pathAt z (Parisi.Spatial.depth d) a) :
    Parisi.Spatial.backward H s 0 Y = Real.log (AuxPath.IP.base H s z) := by
  have hf : (fun σ => H σ + Parisi.Spatial.twist (fun _ => 1) Y σ) =
      AuxPath.IP.fieldEnergy H s z := by
    funext σ
    exact congrArg (fun t => H σ + t) (twist_root_eq s z Y hY σ)
  show Real.log (Parisi.partition (fun σ => H σ + Parisi.Spatial.twist (fun _ => 1) Y σ)) =
    Real.log (Parisi.partition (AuxPath.IP.fieldEnergy H s z))
  rw [hf]

private lemma base_pos (H : Parisi.Spin (Parisi.Torus d L) → ℝ) (s : ℝ)
    (z : Parisi.Spatial.Path d L) : 0 < AuxPath.IP.base H s z := by
  unfold AuxPath.IP.base Parisi.partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩

private lemma exp_sub_eq_base (H : Parisi.Spin (Parisi.Torus d L) → ℝ) (s : ℝ)
    (z : Parisi.Spatial.Path d L) (Y : Parisi.Spatial.Vec d L)
    (hY : ∀ a, Y a = s * Parisi.Spatial.pathAt z (Parisi.Spatial.depth d) a) (C : ℝ) :
    Real.exp (Parisi.Spatial.backward H s 0 Y - C) =
      Real.exp (-C) * AuxPath.IP.base H s z := by
  rw [sub_eq_add_neg, Real.exp_add, backward_zero_eq H s z Y hY,
    Real.exp_log (base_pos H s z), mul_comm]

private lemma product_eq_density (hterm : Parisi.auxPathIPTerminalStatement)
    (H : AuxPath.IP.Energy d L) (s : ℝ) (v : AuxPath.IP.NoisePath d L) :
    noiseLeafProduct (Parisi.Spatial.depth d) (AuxPath.IP.mult H s)
        (AuxPath.IP.updateField d L s) 0 v =
      AuxPath.IP.densityFactor H s (noiseLeafMark (Parisi.Spatial.depth d) v) := by
  have hP : noiseLeafProduct (Parisi.Spatial.depth d) (AuxPath.IP.mult H s)
        (AuxPath.IP.updateField d L s) 0 v =
      ENNReal.ofReal (Real.exp (noiseLeafTerminal (Parisi.Spatial.depth d)
        (AuxPath.IP.continuation H s) (AuxPath.IP.updateField d L s) 0 v
          - AuxPath.IP.continuation H s 0 0)) :=
    noiseLeafProduct_telescoping (Parisi.Spatial.depth d) (AuxPath.IP.continuation H s)
      (AuxPath.IP.updateField d L s) 0 v
  have hT := hterm d L H s (Parisi.Spatial.depth d) 0 (Nat.zero_add _) 0 v
  have hT' : noiseLeafTerminal (Parisi.Spatial.depth d) (AuxPath.IP.continuation H s)
      (AuxPath.IP.updateField d L s) 0 v =
      Parisi.Spatial.backward H s 0 (fun a => (0 : Parisi.Spatial.Vec d L) a +
        s * Real.sqrt (Parisi.Spatial.delta d) * ∑ j, noiseLeafMark (Parisi.Spatial.depth d) v j a) := by
    simpa only [Nat.zero_add] using hT
  have hY : ∀ a, (fun a => (0 : Parisi.Spatial.Vec d L) a +
      s * Real.sqrt (Parisi.Spatial.delta d) * ∑ j, noiseLeafMark (Parisi.Spatial.depth d) v j a) a =
      s * Parisi.Spatial.pathAt (noiseLeafMark (Parisi.Spatial.depth d) v)
        (Parisi.Spatial.depth d) a := by
    intro a
    show (0 : Parisi.Spatial.Vec d L) a +
        s * Real.sqrt (Parisi.Spatial.delta d) * ∑ j, noiseLeafMark (Parisi.Spatial.depth d) v j a =
      s * Parisi.Spatial.pathAt (noiseLeafMark (Parisi.Spatial.depth d) v)
        (Parisi.Spatial.depth d) a
    rw [pathAt_depth_eq]
    simp only [Pi.zero_apply, zero_add]
    ring
  rw [hP, hT']
  exact congrArg ENNReal.ofReal (exp_sub_eq_base H s (noiseLeafMark (Parisi.Spatial.depth d) v)
    (fun a => (0 : Parisi.Spatial.Vec d L) a +
      s * Real.sqrt (Parisi.Spatial.delta d) * ∑ j, noiseLeafMark (Parisi.Spatial.depth d) v j a)
    hY (AuxPath.IP.continuation H s 0 0))

public theorem auxPathIPFactor : Parisi.auxPathIPFactorStatement := by
  unfold Parisi.auxPathIPFactorStatement
  intro hterm d L H s
  refine ⟨fun p v => ?_, fun p v => ?_⟩
  · exact (product_eq_density hterm H s
        (labeledNoiseLeaf (Parisi.Spatial.Vec d L) (Parisi.Spatial.depth d)
          (p.1, markForestOfCoords (Parisi.Spatial.Vec d L) (Parisi.Spatial.depth d) p.2) v)).trans
      (congrArg (AuxPath.IP.densityFactor H s)
        (funext fun i => noiseLeafMark_labeled (Parisi.Spatial.depth d) p.1 p.2 v i))
  · exact product_eq_density hterm H s v

end Parisi.AuxPath.Proofs
