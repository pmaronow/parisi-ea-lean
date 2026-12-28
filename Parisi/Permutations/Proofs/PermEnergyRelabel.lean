module
public import Parisi.Permutations.Statements.Relabel

namespace Parisi.Permutations.Proofs

open Parisi

private lemma edgeEntry_relabel {V : Type} (K : Profile V) (π : Equiv.Perm V)
    (e f : Edge V) (hf : f.val = Sym2.map π e.val) :
    edgeEntry (permRelabel K π) e = edgeEntry K f := by
  unfold edgeEntry
  rw [hf]
  generalize e.val = s
  refine Sym2.inductionOn s (fun i j => ?_)
  simp [permRelabel, Sym2.map_mk, Sym2.lift_mk]

private lemma edgeSign_relabel {V : Type} (σ : Spin V) (π : Equiv.Perm V)
    (e f : Edge V) (hf : f.val = Sym2.map π e.val) :
    edgeSign (σ ∘ π) e = edgeSign σ f := by
  unfold edgeSign
  rw [hf]
  generalize e.val = s
  refine Sym2.inductionOn s (fun i j => ?_)
  simp [Sym2.map_mk, Sym2.lift_mk]

private lemma amplitudes_relabel {V : Type} (p : Parameters) (K : Profile V)
    (π : Equiv.Perm V) (ρ : Equiv.Perm (Edge V))
    (hρ : ∀ e, (ρ e).val = Sym2.map π e.val) (f : Features V) :
    amplitudes p (permRelabel K π) f =
      amplitudes p K (Equiv.sumCongr π ρ f) := by
  cases f with
  | inl v => simp [amplitudes, Equiv.sumCongr_apply]
  | inr e =>
    simp only [amplitudes, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
    rw [edgeEntry_relabel K π e (ρ e) (hρ e)]

private lemma feature_relabel {V : Type} (σ : Spin V) (π : Equiv.Perm V)
    (ρ : Equiv.Perm (Edge V)) (hρ : ∀ e, (ρ e).val = Sym2.map π e.val)
    (f : Features V) :
    feature (σ ∘ π) f = feature σ (Equiv.sumCongr π ρ f) := by
  cases f with
  | inl v => simp [feature, Equiv.sumCongr_apply]
  | inr e =>
    simp only [feature, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
    rw [edgeSign_relabel σ π e (ρ e) (hρ e)]

public theorem PermEnergyRelabel : Parisi.PermEnergyRelabelStatement := by
  unfold Parisi.PermEnergyRelabelStatement
  intro p V _ _ K π ρ hρ z σ
  unfold profileEnergy amplitudeEnergy
  calc
    ∑ f, amplitudes p (permRelabel K π) f * (z ∘ Equiv.sumCongr π ρ) f *
          feature (σ ∘ π) f
        = ∑ f, amplitudes p K (Equiv.sumCongr π ρ f) * z (Equiv.sumCongr π ρ f) *
            feature σ (Equiv.sumCongr π ρ f) := by
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [amplitudes_relabel p K π ρ hρ f, feature_relabel σ π ρ hρ f]
          rfl
    _ = ∑ f, amplitudes p K f * z f * feature σ f :=
          Equiv.sum_comp (Equiv.sumCongr π ρ)
            (fun f => amplitudes p K f * z f * feature σ f)

end Parisi.Permutations.Proofs
