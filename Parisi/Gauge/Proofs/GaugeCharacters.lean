module
public import Parisi.Gauge.Statements.Action

namespace Parisi.Gauge.Proofs

private lemma spin_eq_sign {V : Type} (σ : Parisi.Spin V) (x : V) :
    SpinGlass.spin σ x = Parisi.sign (σ x) := rfl

private lemma spinMonomial_eq_feature {V : Type} [DecidableEq V] (σ : Parisi.Spin V)
    (j : Parisi.Features V) :
    SpinGlass.spinMonomial (Parisi.gaugeSites V) j σ = Parisi.feature σ j := by
  rcases j with i | ⟨s, hs⟩
  · show (∏ x ∈ ({i} : Finset V), SpinGlass.spin σ x) = Parisi.sign (σ i)
    rw [Finset.prod_singleton, spin_eq_sign]
  · revert hs
    refine Sym2.inductionOn s ?_
    intro a b hs
    have hab : a ≠ b := fun h => hs (Sym2.mk_isDiag_iff.2 h)
    show (∏ x ∈ (s(a, b) : Sym2 V).toFinset, SpinGlass.spin σ x) =
      Parisi.edgeSign σ ⟨s(a, b), hs⟩
    rw [Sym2.toFinset_mk_eq, Finset.prod_pair hab, spin_eq_sign, spin_eq_sign]
    rfl

private lemma sign_spinProduct {V : Type} [DecidableEq V] (σ τ : Parisi.Spin V) (i : V) :
    Parisi.sign (Parisi.Local.spinProduct σ τ i) = Parisi.sign (σ i) * Parisi.sign (τ i) := by
  show Parisi.sign (decide (σ i = τ i)) = Parisi.sign (σ i) * Parisi.sign (τ i)
  cases hσ : σ i <;> cases hτ : τ i <;> simp [Parisi.sign]

public theorem GaugeCharacters : Parisi.GaugeCharactersStatement := by
  unfold Parisi.GaugeCharactersStatement
  intro V _
  refine ⟨?_, fun σ τ i => sign_spinProduct σ τ i⟩
  unfold Parisi.gaugeCharacters
  refine ⟨fun σ j => spinMonomial_eq_feature σ j, fun σ z => ?_⟩
  funext j
  show z j * SpinGlass.spinMonomial (Parisi.gaugeSites V) j σ = Parisi.feature σ j * z j
  rw [spinMonomial_eq_feature]
  exact mul_comm _ _

end Parisi.Gauge.Proofs
