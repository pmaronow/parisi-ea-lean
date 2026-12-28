module
public import Parisi.Profile.Statements.Columns

namespace Parisi.Profile.Proofs

open Parisi Parisi.Local

private theorem extend_outside {V : Type} [DecidableEq V] (i : V)
    (τ : Spin (Outside i)) (b : Bool) (j : Outside i) :
    profileExtend i (τ, b) j.val = τ j := by
  simp [profileExtend, j.property]

private theorem keep_amp_edge {V : Type} (p : Parameters) (K : Profile V) (i : V)
    (s : Sym2 (Outside i)) (hs : ¬ s.IsDiag) :
    amplitudes p K (profileKeep i (Sum.inr ⟨s, hs⟩)) =
      amplitudes p (cavityProfile K i) (Sum.inr ⟨s, hs⟩) := by
  revert hs
  induction s using Sym2.ind with
  | h a b => intro hs; rfl

private theorem keep_feat_edge {V : Type} [DecidableEq V] (i : V)
    (τ : Spin (Outside i)) (b : Bool) (s : Sym2 (Outside i)) (hs : ¬ s.IsDiag) :
    feature (profileExtend i (τ, b)) (profileKeep i (Sum.inr ⟨s, hs⟩)) =
      feature τ (Sum.inr ⟨s, hs⟩) := by
  revert hs
  induction s using Sym2.ind with
  | h a c =>
    intro hs
    simp only [feature, profileKeep, Sum.elim_inr, edgeSign, Sym2.map_mk, Sym2.lift_mk,
      extend_outside]

private theorem keep_amp_vertex {V : Type} (p : Parameters) (K : Profile V) (i : V)
    (j : Outside i) :
    amplitudes p K (profileKeep i (Sum.inl j)) =
      amplitudes p (cavityProfile K i) (Sum.inl j) := by
  rfl

private theorem keep_feat_vertex {V : Type} [DecidableEq V] (i : V)
    (τ : Spin (Outside i)) (b : Bool) (j : Outside i) :
    feature (profileExtend i (τ, b)) (profileKeep i (Sum.inl j)) =
      feature τ (Sum.inl j) := by
  simp only [feature, profileKeep, Sum.elim_inl, extend_outside]

public theorem profileKeepTerms : Parisi.profileKeepTermsStatement := by
  intro p V hV K i τ b e
  rcases e with j | ⟨s, hs⟩
  · exact ⟨keep_amp_vertex p K i j, keep_feat_vertex i τ b j⟩
  · exact ⟨keep_amp_edge p K i s hs, keep_feat_edge i τ b s hs⟩

end Parisi.Profile.Proofs
