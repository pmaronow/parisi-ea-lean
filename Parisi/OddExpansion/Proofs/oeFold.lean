module
public import Parisi.OddExpansion.Statements.Sums

namespace Parisi.OddExpansion.Proofs

private theorem mass_cons_eq {X : Type} (p : ℝ × X) (t : List (ℝ × X)) :
    Parisi.Spatial.mass (p :: t) = |p.1| + Parisi.Spatial.mass t := by
  simp [Parisi.Spatial.mass]

private theorem evalList_cons_eq {X : Type} (p : ℝ × X) (t : List (ℝ × X))
    (g : X → ℝ) :
    Parisi.Spatial.evalList (p :: t) g = p.1 * g p.2 + Parisi.Spatial.evalList t g := by
  simp [Parisi.Spatial.evalList]

public theorem oeFold : Parisi.oeFoldStatement := by
  unfold Parisi.oeFoldStatement
  intro d L Y l Good f val err h0 hval hblend
  induction l with
  | nil =>
    intro _
    refine ⟨Parisi.oeZero d L, ?_, fun y => ?_⟩
    · simpa [Parisi.Spatial.mass] using h0
    · simp [Parisi.Spatial.mass, Parisi.Spatial.evalList, hval]
  | cons p t ih =>
    intro hmem
    obtain ⟨G, hG, hGy⟩ := ih (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
    obtain ⟨E, hE, hEy⟩ := hmem p (by simp)
    refine ⟨Parisi.oeBlend p.1 1 E G, ?_, fun y => ?_⟩
    · rw [mass_cons_eq]
      exact (hblend p.1 (Parisi.Spatial.mass t) E G hE hG).1
    · have hv := (hblend p.1 (Parisi.Spatial.mass t) E G hE hG).2 y
      have key : Parisi.Spatial.evalList (p :: t) (fun u => f u y)
          - val (Parisi.oeBlend p.1 1 E G) y
          = p.1 * (f p.2 y - val E y)
            + (Parisi.Spatial.evalList t (fun u => f u y) - val G y) := by
        simp only [hv, evalList_cons_eq]
        ring
      rw [key, mass_cons_eq]
      calc |p.1 * (f p.2 y - val E y)
            + (Parisi.Spatial.evalList t (fun u => f u y) - val G y)|
          ≤ |p.1 * (f p.2 y - val E y)|
            + |Parisi.Spatial.evalList t (fun u => f u y) - val G y| := abs_add_le _ _
        _ = |p.1| * |f p.2 y - val E y|
            + |Parisi.Spatial.evalList t (fun u => f u y) - val G y| := by rw [abs_mul]
        _ ≤ |p.1| * err y + Parisi.Spatial.mass t * err y :=
            add_le_add (mul_le_mul_of_nonneg_left (hEy y) (abs_nonneg _)) (hGy y)
        _ = (|p.1| + Parisi.Spatial.mass t) * err y := by ring

end Parisi.OddExpansion.Proofs
