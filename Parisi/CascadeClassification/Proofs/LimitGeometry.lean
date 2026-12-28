module
public import Parisi.CascadeClassification.Statements.Approximation

namespace Parisi.CascadeClassification.Proofs

open MeasureTheory Filter Set Topology
open OAI.IsingPerceptron

public theorem LimitGeometry : Parisi.CascadeClassification.LimitGeometryStatement := by
  intro hg ν μ h
  obtain ⟨q, hq, φ, _, ht⟩ := h
  obtain ⟨hmono, hbd, _⟩ := hq
  have ha : ∀ k, Monotone (uniformCellAverage q (φ k)) :=
    fun k => uniformCellAverage_monotone hmono hbd (φ k)
  have h0 : ∀ k, 0 ≤ uniformCellAverage q (φ k) 0 :=
    fun k => (uniformCellAverage_mem hmono hbd (φ k) 0).1
  have h1 : ∀ k, uniformCellAverage q (φ k) (φ k) ≤ 1 :=
    fun k => (uniformCellAverage_mem hmono hbd (φ k) (φ k)).2
  have hL : Tendsto (fun k => cascadeCompactLaw (φ k) (uniformExponent (φ k))
      (uniformCellAverage q (φ k))) atTop (𝓝 μ) := ht
  have hgeom := (cascadeCompact_limit_geometry (n := φ)
    (b := fun k => uniformExponent (φ k)) (a := fun k => uniformCellAverage q (φ k))
    ha h0 h1 hL).1
  filter_upwards [hgeom] with z hz
  exact hg (Parisi.CascadeClassification.project z) hz

end Parisi.CascadeClassification.Proofs
