module
public import Parisi.PinnedPairing.Statements.Expectations

namespace Parisi.PinnedPairing.Proofs

open MeasureTheory

public theorem ppAbs : Parisi.ppAbsStatement := by
  intro d L p i n U hgood hU
  have hV : Parisi.Spatial.First n (fun σ => |U σ|) := by
    intro σ τ h
    show |U σ| = |U τ|
    rw [hU σ τ h]
  obtain ⟨-, hUint⟩ := hgood ∅ n U hU
  obtain ⟨-, hVint⟩ := hgood ∅ n (fun σ => |U σ|) hV
  show |∫ ω, Parisi.ppInner U (Parisi.ppLaw p i ∅ ω) ∂(Parisi.Spatial.ambient d L)|
      ≤ ∫ ω, Parisi.ppInner (fun σ => |U σ|) (Parisi.ppLaw p i ∅ ω)
        ∂(Parisi.Spatial.ambient d L)
  calc |∫ ω, Parisi.ppInner U (Parisi.ppLaw p i ∅ ω) ∂(Parisi.Spatial.ambient d L)|
      ≤ ∫ ω, |Parisi.ppInner U (Parisi.ppLaw p i ∅ ω)| ∂(Parisi.Spatial.ambient d L) :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ ω, Parisi.ppInner (fun σ => |U σ|) (Parisi.ppLaw p i ∅ ω)
          ∂(Parisi.Spatial.ambient d L) :=
        MeasureTheory.integral_mono hUint.abs hVint (fun ω => by
          unfold Parisi.ppInner
          exact MeasureTheory.abs_integral_le_integral_abs)

end Parisi.PinnedPairing.Proofs
