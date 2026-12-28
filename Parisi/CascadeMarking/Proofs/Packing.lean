module
public import Parisi.CascadeMarking.Statements.Evaluation
public import Parisi.PoissonWeights.Assembly.Reindex
public import Parisi.PoissonWeights.Proofs.WeightAtom
public import Parisi.PoissonWeights.Proofs.CountableLaw
public import Parisi.PoissonWeights.Proofs.AtomMeasurable
public import Parisi.PoissonWeights.Proofs.PlaceBijective
public import Parisi.PoissonWeights.Proofs.ReindexPi
public import Parisi.PoissonWeights.Proofs.SeparateRoot
public import Parisi.PoissonWeights.Proofs.MapRows
public import Parisi.PoissonWeights.Proofs.JoinSplit
public import Parisi.PoissonWeights.Proofs.SplitJoin
public import Parisi.PoissonWeights.Proofs.UnpackMeasurable
public import Parisi.PoissonWeights.Proofs.PathStep
public import Parisi.PoissonWeights.Proofs.TotalAdapter
public import Parisi.PoissonWeights.Proofs.LabeledAtom
public import Parisi.PoissonWeights.Proofs.PushAtoms

namespace Parisi.CascadeMarking.Proofs

private theorem labels_encode_all : ∀ (r : ℕ) (α : Parisi.Cascade.Branches r),
    Parisi.CascadeMarking.labels r (Parisi.PoissonWeights.encode r α) = α := by
  intro r
  induction r with
  | zero =>
    intro α
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro α
    have he : Parisi.PoissonWeights.encode (n+1) α =
        (Nat.unpair (α 0), Parisi.PoissonWeights.encode n (Fin.tail α)) := rfl
    rw [he]
    show (Fin.cons (Nat.pair (Nat.unpair (α 0)).1 (Nat.unpair (α 0)).2)
        (Parisi.CascadeMarking.labels n (Parisi.PoissonWeights.encode n (Fin.tail α)))
        : Parisi.Cascade.Branches (n+1)) = α
    rw [Nat.pair_unpair, ih, Fin.cons_self_tail]

public theorem Packing : Parisi.CascadeMarking.PackingStatement := by
  unfold Parisi.CascadeMarking.PackingStatement
  intro r b
  have hR : Parisi.PoissonWeights.ReindexStatement :=
    Parisi.PoissonWeights.reindex_of_leaves
      Parisi.PoissonWeights.Proofs.WeightAtom
      Parisi.PoissonWeights.Proofs.CountableLaw
      Parisi.PoissonWeights.Proofs.AtomMeasurable
      Parisi.PoissonWeights.Proofs.PlaceBijective
      Parisi.PoissonWeights.Proofs.ReindexPi
      Parisi.PoissonWeights.Proofs.SeparateRoot
      Parisi.PoissonWeights.Proofs.MapRows
      Parisi.PoissonWeights.Proofs.JoinSplit
      Parisi.PoissonWeights.Proofs.SplitJoin
      Parisi.PoissonWeights.Proofs.UnpackMeasurable
      Parisi.PoissonWeights.Proofs.PathStep
      Parisi.PoissonWeights.Proofs.TotalAdapter
      Parisi.PoissonWeights.Proofs.LabeledAtom
      Parisi.PoissonWeights.Proofs.PushAtoms
  obtain ⟨hlaw, _, hpath, _, _, hleaf⟩ := hR
  refine ⟨{ tree := Parisi.PoissonWeights.pack r
            leaf := Parisi.PoissonWeights.encode r
            law := hlaw r (Parisi.CascadeMarking.cut r b) b (fun _ => rfl)
            decode := labels_encode_all r
            branch := fun ω α => (hpath r (Parisi.CascadeMarking.cut r b) ω α).symm }, ?_⟩
  unfold Parisi.CascadeMarking.CarriesWeights
  intro ω h₀ htop
  exact hleaf r (Parisi.CascadeMarking.cut r b) ω h₀ htop

end Parisi.CascadeMarking.Proofs
