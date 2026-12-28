module
public import Parisi.PinProducts.Statements.Integration
public import Parisi.PinProducts.Statements.Likelihood
public import Parisi.PinProducts.Statements.Numerator

public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

theorem PPPiece_of_lift (liftW : PPLiftStatement) (obs : PPObservablesStatement) :
    PPPieceStatement := by
  intro p i d L B last w j D σ facts mg tr inc
  obtain ⟨mf, bf⟩ := obs.2.1 d L last j σ
  obtain ⟨iw, eq⟩ := tr (PP.slope B D σ)
  obtain ⟨h, h'⟩ := liftW p i d L B facts mg (PP.tupleMass last σ) _ mf bf inc iw
  exact ⟨h, h'.trans (congrArg (fun r => r *
    ∫ e, PP.tupleMass last σ (PP.G p i B e) ∂ambient d L) eq)⟩

theorem PPBlockEval_of_pieces (model : PPNModelStatement) (sum : PPFiniteSumStatement)
    (inc : PPIncidentStatement) (tilt : PPTiltSumStatement) (expand : PPTupleExpansionStatement)
    (piece : PPPieceStatement) : PPBlockEvalStatement := by
  intro p i d L B last w j D facts mw support tr sub
  obtain ⟨mg, nums⟩ := model p i d L B
  exact sum _ _ (ambient d L) Finset.univ (PP.piece p i B last w D) _
    (PP.changed p i B last w D)
    (fun e => expand p i d L B last w j D e
      (fun l => (nums e).2 _ (sub l)) (fun σ => tilt p d L B j D σ e.1))
    (fun σ _ => piece p i d L B last w j D σ facts mg tr
      ((inc p d L B w mw support).2 j D σ))

theorem PPGoodValue_of_replica (density : PPDensityStatement) (model : PPNModelStatement)
    (obs : PPObservablesStatement) (atoms : PPAtomSumStatement)
    (mark : PPMarkedSumStatement) : PPGoodValueStatement := by
  intro p i d L B last w k S T R facts good
  let : IsProbabilityMeasure (ambient d L) := (density p d L B facts).1
  have mg := (model p i d L B).1
  have h := mark (Env d L) (Fin k → Spin (Torus d L)) (ambient d L)
    (fun σ e => PP.tupleMass last σ (PP.G p i B e))
    (fun σ => ∏ l, character (T l) (σ l)) R (fun e => PP.means T last (PP.G p i B e))
    (fun σ => ⟨(obs.2.1 d L last k σ).1.comp mg, fun e => (obs.2.1 d L last k σ).2 _⟩)
    (fun e => atoms d L k T last _)
  rw [obs.1 p i d L B k T last]
  unfold PP.value
  simp_rw [good]
  exact h.2

end Parisi
