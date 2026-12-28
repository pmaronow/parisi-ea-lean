module
public import Parisi.SpectralMoments.Statements.Symmetry

namespace Parisi.SpectralMoments.Proofs

open Parisi.Spatial

private theorem smAct_apply_eq {d : Parisi.Dim} {L : Parisi.Side}
    (M : Parisi.Spatial.Mat d L) (U : Parisi.Torus d L → Parisi.Torus d L)
    (hU : Function.Bijective U) (hM : ∀ x y, M (U x) (U y) = M x y)
    (v : Parisi.Spatial.Vec d L) (x : Parisi.Torus d L) :
    act M (v ∘ U) x = act M v (U x) := by
  show ∑ y, M x y * (v ∘ U) y = ∑ y, M (U x) y * v y
  refine Fintype.sum_bijective U hU (fun y => M x y * (v ∘ U) y)
    (fun y => M (U x) y * v y) (fun y => ?_)
  show M x y * v (U y) = M (U x) (U y) * v (U y)
  rw [hM x y]

public theorem SmAct : Parisi.SmActStatement := by
  intro d L M U hU hM v
  funext x
  exact smAct_apply_eq M U hU hM v x

end Parisi.SpectralMoments.Proofs
