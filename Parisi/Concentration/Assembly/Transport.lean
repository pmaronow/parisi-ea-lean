module
public import Parisi.Concentration.Statements.Transport
public import Parisi.Concentration.Statements.Density
public import Parisi.Concentration.Statements.Smoothing
import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace Parisi
open MeasureTheory Local Contracts

theorem concZero_of_lip : ConcZeroStatement := by
  intro I _ P f h
  have he : f = fun _ => f 0 := by
    funext x
    apply sub_eq_zero.mp
    exact (sq_nonpos_iff _).mp (by simpa using h x 0)
  rw [he]
  exact ⟨integrable_const _, fun _ => by simp [concCenter]⟩

theorem concEmpty_of_zero (hz : ConcZeroStatement) : ConcEmptyStatement := by
  intro I _ _ P f L
  have hlip : lip 0 f := by
    intro x y
    rw [Subsingleton.elim x y, sub_self]
    simp
  obtain ⟨hi, hc⟩ := hz I P f hlip
  refine ⟨hi, ?_⟩
  intro t ht
  have he : {x | t ≤ |concCenter P f x|} = ∅ := by
    ext x
    simp [hc, ht.not_ge]
  rw [he, measureReal_empty]
  exact mul_nonneg zero_le_two (Real.exp_pos _).le

theorem concIntegrable_of_brascamp (hu : ConcUniformStatement) : ConcIntegrableStatement := by
  intro hb I _ P hp f L hL h
  classical
  have hi := ((hb I P 1 one_pos hp).2 L f hL.le h).1
  have hc := (hu I f L h).continuous
  exact MemLp.integrable (q := 2) one_le_two
    ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hi)

theorem concTransport_of_fin (hr : ConcReindexStatement) (hv : ConcVolumeStatement)
    (hu : ConcUniformStatement) (hp : ConcPullStatement) (ht : ConcFinTailStatement) :
    ConcTransportStatement := by
  intro I _ P hP f L hL h hi
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  obtain ⟨hm, hmi, V, hV⟩ := hr I n e P hP
  obtain ⟨hig, he⟩ := hp I n e hm hmi P f (hu I f L h).continuous.measurable hi
  have hlg : lip L (f ∘ concChange e.symm) := by
    intro x y
    rw [← (hv (Fin n) I e.symm).2.2 (x - y)]
    exact h (concChange e.symm x) (concChange e.symm y)
  intro t ht'
  rw [he t]
  exact ht n _ V hV _ L hL hlg hig t ht'

theorem concentration_of_transport (hi : ConcIntegrableStatement) (he : ConcEmptyStatement)
    (ht : ConcTransportStatement) (hb : BrascampStatement) : ConcentrationStatement := by
  intro I _ P hP f L hL h
  cases isEmpty_or_nonempty I with
  | inl hI => exact he I P f L
  | inr _ =>
    have hf := hi hb I P hP f L hL h
    exact ⟨hf, ht I P hP f L hL h hf⟩

end Parisi
