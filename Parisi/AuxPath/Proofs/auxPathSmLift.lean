module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial

private theorem rate_pos_of_lt (d : Dim) (j : ℕ) (hj : j < depth d) :
    0 < auxPathSmRate d j := by
  have hlev : j + 1 < levels d := by
    have h : levels d = depth d + 1 := rfl
    omega
  have hR : (0:ℝ) < (levels d : ℝ) := by
    have h0 : 0 < levels d := by omega
    exact_mod_cast h0
  have hlt : ((j + 1 : ℕ) : ℝ) < (levels d : ℝ) := by
    exact_mod_cast hlev
  unfold auxPathSmRate
  exact div_pos (sub_pos.mpr hlt) hR

private noncomputable def liftMap (d : Dim) (L : Side) (s : ℝ) :
    Vec d L →L[ℝ] AuxPathSmSpace d L :=
  ContinuousLinearMap.prod (0 : Vec d L →L[ℝ] (Spin (Torus d L) → ℝ))
    ((s * Real.sqrt (delta d)) • ContinuousLinearMap.id ℝ (Vec d L))

private theorem liftMap_apply (d : Dim) (L : Side) (s : ℝ) (y : Vec d L) :
    liftMap d L s y = (0, (s * Real.sqrt (delta d)) • y) := by
  simp [liftMap]

private theorem add_liftMap (d : Dim) (L : Side) (s : ℝ) (w : AuxPathSmSpace d L)
    (y : Vec d L) :
    w + liftMap d L s y = (w.1, fun a => w.2 a + s * Real.sqrt (delta d) * y a) := by
  obtain ⟨w1, w2⟩ := w
  rw [liftMap_apply]
  simp only [Prod.mk_add_mk, add_zero]
  congr 1

public theorem auxPathSmLift : Parisi.auxPathSmLiftStatement := by
  intro d L s j hj
  refine ⟨rate_pos_of_lt d j hj, liftMap d L s, ?_, ?_⟩
  · intro w y
    exact add_liftMap d L s w y
  · funext w
    have hint : ∀ y : Vec d L,
        Real.exp (auxPathSmRate d j * auxPathSmBack d L s j (w + liftMap d L s y))
          = Real.exp (auxPathSmRate d j *
              backward w.1 s j (fun a => w.2 a + s * Real.sqrt (delta d) * y a)) := by
      intro y
      rw [add_liftMap]
      rfl
    simp only [auxPathSmAvg, hint]
    rfl

end Parisi.AuxPath.Proofs
