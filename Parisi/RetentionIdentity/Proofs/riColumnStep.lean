module
public import Parisi.RetentionIdentity.Statements.Transport

namespace Parisi.RetentionIdentity.Proofs

open Parisi

private theorem sym2_lift_comp_map {α β γ : Type} (g : β → β → γ) (hg : ∀ a b, g a b = g b a)
    (e : α ≃ β) (s : Sym2 α) :
    Sym2.lift ⟨fun i j => g (e i) (e j), fun a b => hg (e a) (e b)⟩ s =
      Sym2.lift ⟨g, hg⟩ (Sym2.map e s) := by
  refine Sym2.ind ?_ s
  intro x y
  simp only [Sym2.lift_mk, Sym2.map_mk]

private theorem edgeEntry_transport {V W : Type} (e : V ≃ W) (K : Profile W)
    (f : Edge V) (f' : Edge W) (h : f'.val = Sym2.map e f.val) :
    edgeEntry (fun i j => K (e i) (e j)) f = edgeEntry K f' := by
  unfold edgeEntry
  rw [h]
  exact sym2_lift_comp_map (fun i j => (K i j + K j i) / 2) (fun a b => by simp only [add_comm]) e f.val

private theorem edgeSign_transport {V W : Type} (e : V ≃ W) (σ : Spin W)
    (f : Edge V) (f' : Edge W) (h : f'.val = Sym2.map e f.val) :
    edgeSign (σ ∘ e) f = edgeSign σ f' := by
  unfold edgeSign
  rw [h]
  exact sym2_lift_comp_map (fun i j => sign (σ i) * sign (σ j)) (fun a b => mul_comm _ _) e f.val

public theorem riColumnStep : Parisi.riColumnStepStatement := by
  intro hE V W e
  obtain ⟨de, hde⟩ := hE V W e
  refine ⟨Equiv.sumCongr e de, fun p K b => ?_, fun σ b => ?_⟩
  · cases b with
    | inl i => rfl
    | inr f =>
      show Real.sqrt (p.t * edgeEntry (fun i j => K (e i) (e j)) f) =
        Real.sqrt (p.t * edgeEntry K (de f))
      rw [edgeEntry_transport e K f (de f) (hde f)]
  · cases b with
    | inl i => rfl
    | inr f => exact edgeSign_transport e σ f (de f) (hde f)

end Parisi.RetentionIdentity.Proofs
