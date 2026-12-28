module
public import Parisi.SingleTransfer.Statements.Symmetry

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.ST Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem torusDist_translate (hG : Parisi.Contracts.GeometryStatement)
    (a x y : Torus d L) : torusDist (a + x) (a + y) = torusDist x y := by
  rw [add_comm a x, add_comm a y]
  exact ((hG d).2.2 L).2.2.2.2.1 x y a

private theorem torusK_translate (hG : Parisi.Contracts.GeometryStatement)
    (a x y : Torus d L) : torusK d L (a + x) (a + y) = torusK d L x y := by
  unfold torusK
  rw [torusDist_translate hG a x y]

private theorem edgeEntry_translate {V : Type} (K : Profile V) (f : V → V)
    (hK : ∀ x y, K (f x) (f y) = K x y) (s : Sym2 V) (h : ¬ (s.map f).IsDiag)
    (hs : ¬ s.IsDiag) :
    edgeEntry K ⟨s.map f, h⟩ = edgeEntry K ⟨s, hs⟩ := by
  induction s using Sym2.inductionOn with
  | hf i j => simp only [edgeEntry, Sym2.map_mk, Sym2.lift_mk, hK]

private theorem amplitudes_translate (hG : Parisi.Contracts.GeometryStatement) (p : Parameters)
    (a : Torus d L) (e : Col d L) :
    amplitudes p (torusK d L) (shiftCol a e) = amplitudes p (torusK d L) e := by
  rcases e with x | ⟨s, hs⟩
  · rfl
  · show Real.sqrt (p.t * edgeEntry (torusK d L) ⟨s.map (a + ·), _⟩) =
      Real.sqrt (p.t * edgeEntry (torusK d L) ⟨s, hs⟩)
    exact congrArg (fun t => Real.sqrt (p.t * t))
      (edgeEntry_translate (torusK d L) (fun x => a + x) (torusK_translate hG a) s _ hs)

private theorem profile_translate (hG : Parisi.Contracts.GeometryStatement) (p : Parameters)
    (a : Torus d L) (hbij : Function.Bijective (shiftCol a))
    (hfeat : ∀ σ i, feature (shiftX a σ) i = feature σ (shiftCol a i))
    (w : W d L) (σ : X d L) :
    profileEnergy p (torusK d L) (shiftW a w) (shiftX a σ) =
      profileEnergy p (torusK d L) w σ := by
  have hsum : ∑ e, (fun f => amplitudes p (torusK d L) f * w f * feature σ f) (shiftCol a e)
      = ∑ e, amplitudes p (torusK d L) e * w e * feature σ e :=
    Equiv.sum_comp (Equiv.ofBijective (shiftCol a) hbij)
      (fun f => amplitudes p (torusK d L) f * w f * feature σ f)
  simp only [profileEnergy, amplitudeEnergy]
  rw [← hsum]
  refine Finset.sum_congr rfl fun e _ => ?_
  show amplitudes p (torusK d L) e * w (shiftCol a e) * feature (shiftX a σ) e =
    amplitudes p (torusK d L) (shiftCol a e) * w (shiftCol a e) * feature σ (shiftCol a e)
  rw [amplitudes_translate hG p a e, hfeat]

private theorem twist_translate (a : Torus d L) (x : Vec d L) (σ : X d L) :
    twist (fun _ => 1) (shiftV a x) (shiftX a σ) = twist (fun _ => 1) x σ := by
  unfold twist shiftV shiftX
  exact Equiv.sum_comp (Equiv.addLeft a) (fun y => (fun _ => (1 : ℝ)) y * x y * sign (σ y))

private theorem signed_of_perm {I : Type} (R : (I → ℝ) → I → ℝ) (π : Equiv.Perm I)
    (h : ∀ z i, R z i = z (π i)) : Parisi.ST.Signed R := by
  unfold Parisi.ST.Signed
  exact ⟨π, fun _ => 1, fun _ => Or.inl rfl, fun z i => by rw [h z i, one_mul]⟩

public theorem StTranslateAction : Parisi.StTranslateActionStatement := by
  intro hG p d L a hbij hfeat
  unfold Compatible
  refine ⟨signed_of_perm _ (Equiv.ofBijective (shiftCol a) hbij) (fun _ _ => rfl),
    signed_of_perm _ (Equiv.addLeft a) (fun _ _ => rfl), ?_, ?_, ?_⟩
  · refine ⟨fun σ τ h => funext fun x => ?_, fun τ => ⟨fun x => τ (x - a), funext fun x => ?_⟩⟩
    · have h' := congrFun h (x - a)
      simpa [shiftX] using h'
    · simp [shiftX]
  · intro w σ
    exact profile_translate hG p a hbij hfeat w σ
  · intro x σ
    exact twist_translate a x σ

end Parisi.SingleTransfer.Proofs
