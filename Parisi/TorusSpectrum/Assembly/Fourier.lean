module
public import Parisi.TorusSpectrum.Statements.Port
public import Parisi.Core.Interface

public section
noncomputable section
namespace Parisi
open Spatial Contracts

theorem TSBasic_of_adapters (char : TSCharacterStatement) (waves : TSCharactersToWaveStatement)
    (forward : TSForwardAdapterStatement) (inverse : TSInverseSumAdapterStatement)
    (left : TSInversionAdapterStatement) (right : TSSynthesisAdapterStatement)
    (parseval : TSParsevalAdapterStatement) (shift : TSShiftAdapterStatement) :
    TSBasicStatement := by
  have w := waves char
  have f := forward char w
  have g := inverse char
  exact ⟨w, left f g, right f g, parseval f, shift char w f⟩

theorem TSNegLam_of_axes (axes : TSAxesStatement) : TSNegLamStatement := by
  intro d L k
  have eq : permuteAxes (Equiv.refl _) (fun _ => true) k = -k := by
    funext i
    rfl
  exact eq ▸ (axes d L (Equiv.refl _) (fun _ => true) k).1

theorem TSDifference_of_shift (sub : TSFtSubStatement) (shift : TSShiftStatement) :
    TSDifferenceStatement := by
  intro d L v k s
  change ft (v - fun x => v (x + s)) k = _
  rw [sub d L, shift d L, sub_mul, one_mul]

theorem TSStencil_of_geometry (geometry : GeometryStatement) (ns : TSNeighborSumStatement)
    (ks : TSKernelSumStatement) : TSStencilStatement := by
  intro d L v x
  have h := ((geometry d).2.2 L).2.2.2.1 x
  rw [ks d L x h.2, ns d L x h.1]

theorem TSWalk_of_stencil (stencil : TSStencilStatement) (sumFt : TSStencilFtStatement)
    (shift : TSShiftStatement) (waves : TSWaveStatement) (axisPhase : TSAxisPhaseStatement)
    (phase : TSLamPhaseStatement) : TSWalkStatement := by
  intro d L v k
  rw [sumFt stencil, ← phase waves axisPhase d L k, mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul, shift d L, shift d L]

theorem TSFourier_of_basic (geometry : GeometryStatement) (basic : TSBasicStatement)
    (coord : ∀ (L : Side) (a : ZMod L.val), |(ZMod.stdAddChar a).re| ≤ 1)
    (axes : TSAxesStatement) (lamMean : TSLamMeanStatement) (sub : TSFtSubStatement)
    (ns : TSNeighborSumStatement) (ks : TSKernelSumStatement) (sumFt : TSStencilFtStatement)
    (axisPhase : TSAxisPhaseStatement) (phase : TSLamPhaseStatement) :
    TSFourierStatement := by
  obtain ⟨wave, inv, syn, parseval, shift⟩ := basic
  exact ⟨wave, inv, syn, parseval, sub, TSNegLam_of_axes axes, lamMean coord,
    TSWalk_of_stencil (TSStencil_of_geometry geometry ns ks) sumFt shift wave axisPhase phase,
    TSDifference_of_shift sub shift⟩

end Parisi
