module
public import Parisi.Concentration.Statements.Transport

open MeasureTheory

namespace Parisi.Concentration.Proofs

private theorem concChange_symm_comp {I : Type} {n : ℕ} (e : I ≃ Fin n) (x : I → ℝ) :
    Parisi.concChange e.symm (Parisi.concChange e x) = x := by
  funext i
  simp [Parisi.concChange]

public theorem ConcPull : Parisi.ConcPullStatement := by
  intro I _ n e hR hT P f hf hfi Q g
  have hgR : ∀ x, g (Parisi.concChange e x) = f x := by
    intro x
    simp only [g, Function.comp_apply, concChange_symm_comp e x]
  have hgm : Measurable g := hf.comp hT
  have hQ : Q.toMeasure = P.toMeasure.map (Parisi.concChange e) := rfl
  have hcomp : g ∘ Parisi.concChange e = f := funext hgR
  have hint : Integrable g Q.toMeasure := by
    rw [hQ]
    exact (integrable_map_measure hgm.aestronglyMeasurable hR.aemeasurable).2
      (by rw [hcomp]; exact hfi)
  have hmean : ∫ z, g z ∂Q.toMeasure = ∫ x, f x ∂P.toMeasure := by
    rw [hQ, integral_map hR.aemeasurable hgm.aestronglyMeasurable]
    simp only [hgR]
  refine ⟨hint, ?_⟩
  intro t
  have hcc : ∀ z, Parisi.concCenter Q g z = g z - ∫ x, f x ∂P.toMeasure := by
    intro z
    unfold Parisi.concCenter
    rw [hmean]
  have hcc' : ∀ x, Parisi.concCenter Q g (Parisi.concChange e x) = Parisi.concCenter P f x := by
    intro x
    unfold Parisi.concCenter
    rw [hmean, hgR]
  have hcm : Measurable (fun z => Parisi.concCenter Q g z) := by
    have hfun : (fun z => Parisi.concCenter Q g z) = fun z => g z - ∫ x, f x ∂P.toMeasure :=
      funext hcc
    rw [hfun]
    exact hgm.sub_const _
  have habs : Measurable (fun z => |Parisi.concCenter Q g z|) :=
    continuous_abs.measurable.comp hcm
  have hS : MeasurableSet {z | t ≤ |Parisi.concCenter Q g z|} :=
    measurableSet_le measurable_const habs
  have hpre : (Parisi.concChange e) ⁻¹' {z | t ≤ |Parisi.concCenter Q g z|} =
      {x | t ≤ |Parisi.concCenter P f x|} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcc']
  rw [hQ, map_measureReal_apply hR hS, hpre]

end Parisi.Concentration.Proofs
