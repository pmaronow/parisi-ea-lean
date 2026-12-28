module
public import Parisi.RetentionIdentity.Statements.Edges

namespace Parisi.RetentionIdentity.Proofs

private lemma edgeEntry_of_mk {V : Type} (K : Parisi.Profile V) (hK : Parisi.ValidProfile K)
    (e : Parisi.Edge V) (i j : V) (he : e.val = s(i, j)) :
    Parisi.edgeEntry K e = K i j := by
  unfold Parisi.edgeEntry
  rw [he, Sym2.lift_mk]
  linarith [hK.1 i j]

private lemma diag_zero {V : Type} [Fintype V] [DecidableEq V] (p : Parisi.Parameters) (K : Parisi.Profile V)
    (hK : Parisi.ValidProfile K) (i : V) :
    p.t * K i i * (1 - Parisi.Local.pairQ p K i i) = 0 := by
  rw [hK.2.2 i]
  ring

public theorem riOrderedStep : Parisi.riOrderedStepStatement := by
  intro hCount hMoment V _ _ p K hK
  have hg : ∀ (i j : V) (e : Parisi.Edge V), e.val = s(i, j) →
      p.t * K i j * (1 - Parisi.Local.pairQ p K i j) =
        Parisi.riVariance p K e *
          (1 - Parisi.Local.edgeMoment (fun _ => p.γ) (Parisi.riVariance p K) e) := by
    intro i j e he
    rw [(hMoment V p K i j e he).2]
    unfold Parisi.riVariance
    rw [edgeEntry_of_mk K hK e i j he]
  have key := hCount V (fun i j => p.t * K i j * (1 - Parisi.Local.pairQ p K i j))
    (fun e => Parisi.riVariance p K e *
      (1 - Parisi.Local.edgeMoment (fun _ => p.γ) (Parisi.riVariance p K) e))
    (fun i => diag_zero p K hK i) hg
  unfold Parisi.riRate
  exact key.symm

end Parisi.RetentionIdentity.Proofs
