module
public import Parisi.TaylorExpansion.Statements.Evaluation

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private def readList (E : Expansion d L) : List (ℝ × (Node d L ⊕ Emission d L)) :=
  E.children.map (fun a => (a.1, (Sum.inl a.2 : Node d L ⊕ Emission d L))) ++
    E.signals.map (fun a => (a.1, (Sum.inr a.2 : Node d L ⊕ Emission d L)))

private noncomputable def readG : Node d L ⊕ Emission d L → Field d L
  | .inl N => applyChain N.chain N.input.value
  | .inr e => applyChain e.chain e.shift.field

private theorem readList_eval (E : Expansion d L) (f : Node d L ⊕ Emission d L → ℝ) :
    evalList (readList E) f =
      evalList E.children (fun N => f (Sum.inl N)) +
        evalList E.signals (fun e => f (Sum.inr e)) := by
  simp only [readList, evalList, List.map_append, List.sum_append, List.map_map,
    Function.comp_def]

private theorem readList_first (q : ℕ) (E : Expansion d L) (h : tayListFirst q E) :
    ∀ a ∈ readList E, FieldFirst q (readG a.2) := by
  unfold tayListFirst at h
  obtain ⟨h1, h2⟩ := h
  intro a ha
  unfold readList at ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact h1 b hb
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact h2 b hb

private theorem readOutput (E : Expansion d L) (σ : Config d L) (x : Torus d L) :
    tayOutput E σ x = evalList (readList E) (fun a => readG a σ x) := by
  simp only [tayOutput, readList_eval, readG]

public theorem TayReadout : Parisi.TayReadoutStatement := by
  unfold Parisi.TayReadoutStatement
  intro p d L _hlin hList
  unfold Parisi.tayListLinear at hList
  unfold Parisi.tayReadout
  intro i E q hE
  refine ⟨?_, ?_⟩
  ·
    intro F hF
    have hA := (hList (Node d L ⊕ Emission d L) (readList E) (readG (d := d) (L := L))
      q F i ∅ hF (readList_first q E hE)).2
    have hmain : Parisi.tayAverage p i ∅ (fun σ x => F σ x * tayOutput E σ x) =
        evalList (readList E) (fun a => mean fun x =>
          Parisi.Spatial.expect p i ∅ (fun σ => F σ x * readG a σ x)) := by
      unfold Parisi.tayAverage
      simp only [Parisi.Spatial.shiftPins, Finset.image_empty, readOutput]
      exact hA
    exact hmain.trans (readList_eval E _)
  ·
    intro B F hF S _hS
    have hfirst := (hList (Node d L ⊕ Emission d L) (readList E) (readG (d := d) (L := L))
      q F.value i B hF (readList_first q E hE)).1 0
    have hpin : Parisi.Spatial.expect p i B (fun σ => F.value σ 0 * tayOutput E σ 0) =
        evalList (readList E) (fun a =>
          Parisi.Spatial.expect p i B (fun σ => F.value σ 0 * readG a σ 0)) := by
      simp only [readOutput]
      exact hfirst
    exact congrArg
      (fun t => t + Parisi.Spatial.expect p i B (fun σ => E.correction.value σ 0) / d.val)
      (hpin.trans (readList_eval E _))

end Parisi.TaylorExpansion.Proofs
