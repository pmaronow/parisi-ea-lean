module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open Parisi

variable {d : Dim} {L : Side}

private def edgeShift (a : Torus d L) (e : Edge (Torus d L)) : Edge (Torus d L) :=
  ⟨Sym2.map (fun x => x + a) e.1, by
    rw [Sym2.isDiag_map (fun x y (h : x + a = y + a) => by simpa using h)]
    exact e.2⟩

private theorem edgeShift_left_inv (a : Torus d L) (e : Edge (Torus d L)) :
    edgeShift (-a) (edgeShift a e) = e := by
  apply Subtype.ext
  show Sym2.map (fun x => x + -a) (Sym2.map (fun x => x + a) e.1) = e.1
  rw [Sym2.map_map]
  have h : ((fun x : Torus d L => x + -a) ∘ fun x => x + a) = id :=
    funext fun x => by simp
  rw [h, Sym2.map_id]
  rfl

private theorem edgeShift_right_inv (a : Torus d L) (e : Edge (Torus d L)) :
    edgeShift a (edgeShift (-a) e) = e := by
  apply Subtype.ext
  show Sym2.map (fun x => x + a) (Sym2.map (fun x => x + -a) e.1) = e.1
  rw [Sym2.map_map]
  have h : ((fun x : Torus d L => x + a) ∘ fun x => x + -a) = id :=
    funext fun x => by simp
  rw [h, Sym2.map_id]
  rfl

private def edgeShiftEquiv (a : Torus d L) : Edge (Torus d L) ≃ Edge (Torus d L) where
  toFun := edgeShift a
  invFun := edgeShift (-a)
  left_inv := edgeShift_left_inv a
  right_inv := edgeShift_right_inv a

private def featPerm (a : Torus d L) : Equiv.Perm (Features (Torus d L)) :=
  Equiv.sumCongr (Equiv.addRight a) (edgeShiftEquiv a)

private theorem featPerm_inl (a : Torus d L) (x : Torus d L) :
    featPerm a (Sum.inl x) = Sum.inl (x + a) := rfl

private theorem featPerm_inr (a : Torus d L) (e : Edge (Torus d L)) :
    featPerm a (Sum.inr e) = Sum.inr (edgeShift a e) := rfl

private theorem torusK_shift (hT : ∀ x y z : Torus d L, torusDist (x + z) (y + z) = torusDist x y)
    (a x y : Torus d L) : torusK d L (x + a) (y + a) = torusK d L x y := by
  unfold torusK
  rw [hT x y a]

private theorem edgeEntry_shift (hT : ∀ x y z : Torus d L, torusDist (x + z) (y + z) = torusDist x y)
    (a : Torus d L) (e : Edge (Torus d L)) :
    edgeEntry (torusK d L) (edgeShift a e) = edgeEntry (torusK d L) e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y =>
    show edgeEntry (torusK d L) ⟨Sym2.map (fun z => z + a) s(x, y), _⟩ =
      edgeEntry (torusK d L) ⟨s(x, y), he⟩
    simp only [edgeEntry, Sym2.map_mk, Sym2.lift_mk, torusK_shift hT]

private theorem amplitudes_shift (hT : ∀ x y z : Torus d L, torusDist (x + z) (y + z) = torusDist x y)
    (p : Parameters) (a : Torus d L) (f : Features (Torus d L)) :
    amplitudes p (torusK d L) (featPerm a f) = amplitudes p (torusK d L) f := by
  rcases f with x | e
  · rfl
  · show amplitudes p (torusK d L) (Sum.inr (edgeShift a e)) =
      amplitudes p (torusK d L) (Sum.inr e)
    simp only [amplitudes, Sum.elim_inr, edgeEntry_shift hT]

private theorem feature_shift (a : Torus d L) (τ : Spin (Torus d L)) (f : Features (Torus d L)) :
    feature (fun y => τ (y + a)) f = feature τ (featPerm a f) := by
  rcases f with x | e
  · rfl
  · obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h x y =>
      show edgeSign (fun y => τ (y + a)) ⟨s(x, y), he⟩ =
        edgeSign τ ⟨Sym2.map (fun z => z + a) s(x, y), _⟩
      simp only [edgeSign, Sym2.map_mk, Sym2.lift_mk]

private theorem profileEnergy_shift (hT : ∀ x y z : Torus d L, torusDist (x + z) (y + z) = torusDist x y)
    (p : Parameters) (a : Torus d L) (noise : Noise (Torus d L)) (τ : Spin (Torus d L)) :
    profileEnergy p (torusK d L) (noise ∘ featPerm a) (fun y => τ (y + a)) =
      profileEnergy p (torusK d L) noise τ := by
  have hsum : ∑ f, amplitudes p (torusK d L) f * noise (featPerm a f) *
        feature (fun y => τ (y + a)) f =
      ∑ f, amplitudes p (torusK d L) (featPerm a f) * noise (featPerm a f) *
        feature τ (featPerm a f) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [amplitudes_shift hT, feature_shift]
  have hperm := Equiv.sum_comp (featPerm a)
    (fun g => amplitudes p (torusK d L) g * noise g * feature τ g)
  unfold profileEnergy amplitudeEnergy
  simp only [Function.comp_apply]
  rw [hsum, hperm]

public theorem auxPathProjEdges : Parisi.auxPathProjEdgesStatement := by
  intro hG d L a
  have hT := ((hG d).2.2 L).2.2.2.2.1
  refine ⟨featPerm a, ?_⟩
  intro p noise τ
  exact profileEnergy_shift hT p a noise τ

end Parisi.AuxPath.Proofs
