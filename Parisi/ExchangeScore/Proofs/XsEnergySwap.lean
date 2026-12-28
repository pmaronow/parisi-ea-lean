module
public import Parisi.ExchangeScore.Statements.Endpoint

namespace Parisi.ExchangeScore.Proofs

open Parisi.Spatial

private theorem swappedProfile_one (d : Dim) (L : Side) (x s : Torus d L) :
    swappedProfile x s 1 = fun a b => torusK d L (Equiv.swap x (x + s) a) (Equiv.swap x (x + s) b) := by
  funext a b
  simp [swappedProfile]

private theorem edgeEntry_map {V : Type} (K : Profile V) (π : V → V) (e e' : Edge V)
    (h : e'.val = Sym2.map π e.val) :
    edgeEntry (fun a b => K (π a) (π b)) e = edgeEntry K e' := by
  unfold edgeEntry
  rw [h]
  generalize e.val = q
  refine Sym2.ind (fun a b => ?_) q
  simp only [Sym2.map_mk, Sym2.lift_mk]

private theorem edgeSign_map {V : Type} (π : V → V) (hπ : ∀ v, π (π v) = v) (c : Spin V)
    (e e' : Edge V) (h : e'.val = Sym2.map π e.val) :
    edgeSign (c ∘ π) e' = edgeSign c e := by
  unfold edgeSign
  rw [h]
  generalize e.val = q
  refine Sym2.ind (fun a b => ?_) q
  simp only [Sym2.map_mk, Sym2.lift_mk, Function.comp_apply, hπ]

public theorem XsEnergySwap : Parisi.XsEnergySwapStatement := by
  unfold Parisi.XsEnergySwapStatement
  intro d L x s ρ hρ p z c
  unfold xsLift at hρ
  obtain ⟨hinl, hinr⟩ := hρ
  have hπ : ∀ v : Torus d L, Equiv.swap x (x + s) (Equiv.swap x (x + s) v) = v :=
    fun v => Equiv.swap_apply_self _ _ _
  unfold profileEnergy amplitudeEnergy
  rw [swappedProfile_one]
  refine Fintype.sum_equiv ρ _ _ (fun j => ?_)
  rcases j with i | e
  · simp only [Function.comp_apply]
    rw [hinl i]
    simp [amplitudes, feature, hπ]
  · obtain ⟨e', hρe, he'⟩ := hinr e
    simp only [Function.comp_apply]
    rw [hρe]
    simp only [amplitudes, feature, Sum.elim_inr]
    rw [edgeEntry_map (torusK d L) (Equiv.swap x (x + s)) e e' he',
      edgeSign_map (Equiv.swap x (x + s)) hπ (c) e e' he']

end Parisi.ExchangeScore.Proofs
