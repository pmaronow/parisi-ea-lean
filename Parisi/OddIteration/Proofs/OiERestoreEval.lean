module
public import Parisi.OddIteration.Statements.Ends

namespace Parisi.OddIteration.Proofs

private lemma pinnedPair_prefix {d : Parisi.Dim} {L : Parisi.Side}
    (p : Parisi.Parameters) (i : Parisi.Spatial.System)
    (B : Finset (Parisi.Torus d L))
    (F G : Parisi.Spatial.Form d L) (P J : Parisi.Spatial.Chain d L)
    (ψ : Parisi.Spatial.Field d L)
    (h : Parisi.oiECarry F G P) :
    Parisi.Spatial.pinnedPair p i B F (P ++ J) ψ =
      Parisi.Spatial.pinnedPair p i B G J ψ := by
  unfold Parisi.Spatial.pinnedPair
  exact congrArg (Parisi.Spatial.expect p i B) (funext fun σ => h J ψ σ 0)

private lemma evalList_nil_zero {X : Type} (f : X → ℝ) :
    Parisi.Spatial.evalList ([] : List (ℝ × X)) f = 0 := by
  simp [Parisi.Spatial.evalList]

private lemma evalList_restore {d : Parisi.Dim} {L : Parisi.Side}
    (p : Parisi.Parameters) (i : Parisi.Spatial.System)
    (B : Finset (Parisi.Torus d L))
    (F G : Parisi.Spatial.Form d L) (P : Parisi.Spatial.Chain d L)
    (h : Parisi.oiECarry F G P) :
    ∀ l : List (ℝ × Parisi.Spatial.Emission d L),
      Parisi.Spatial.evalList
        (l.map fun a => (a.1, (⟨P ++ a.2.chain, a.2.shift⟩ : Parisi.Spatial.Emission d L)))
        (fun e => Parisi.Spatial.pinnedPair p i B F e.chain e.shift.field) =
      Parisi.Spatial.evalList l
        (fun e => Parisi.Spatial.pinnedPair p i B G e.chain e.shift.field)
  | [] => by simp [Parisi.Spatial.evalList]
  | a :: l => by
    have hA := pinnedPair_prefix p i B F G P a.2.chain a.2.shift.field h
    have ih := evalList_restore p i B F G P h l
    simp only [Parisi.Spatial.evalList, List.map_cons, List.sum_cons] at ih ⊢
    rw [hA, ih]

private lemma pinnedAt_restore {d : Parisi.Dim} {L : Parisi.Side}
    (P : Parisi.Spatial.Chain d L) (E : Parisi.Spatial.Expansion d L)
    (F G : Parisi.Spatial.Form d L)
    (hc : E.children = []) (hcarry : Parisi.oiECarry F G P)
    (p : Parisi.Parameters) (i : Parisi.Spatial.System)
    (B : Finset (Parisi.Torus d L)) :
    (Parisi.oiERestore P E).pinnedAt p i B F = E.pinnedAt p i B G := by
  unfold Parisi.Spatial.Expansion.pinnedAt
  simp only [Parisi.oiERestore, hc, evalList_nil_zero, zero_add]
  rw [evalList_restore p i B F G P hcarry E.signals]

public theorem OiERestoreEval : Parisi.oiERestoreEvalStatement := by
  unfold Parisi.oiERestoreEvalStatement
  intro d L F G P E hc hcarry
  refine ⟨?_, ?_⟩
  · simp [Parisi.Spatial.mass, Parisi.oiERestore, List.map_map, Function.comp_def]
  · intro p i B
    exact pinnedAt_restore P E F G hc hcarry p i B

end Parisi.OddIteration.Proofs
