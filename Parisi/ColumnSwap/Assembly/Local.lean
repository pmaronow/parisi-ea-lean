module
public import Parisi.ColumnSwap.Statements.Local

public section
namespace Parisi
open Spatial ColumnSwap

theorem csDistance_of_geometry : csDistanceStatement := by
  intro hg d L
  have h := (hg d).2.2 L
  exact ⟨h.1, h.2.2.2.2.1⟩

theorem csTerm_of_products (off : csOffsetsStatement) (radiusBound : csOffsetRadiusStatement)
    (moveEq : csTurnMoveStatement) (atom : csAtomDiffStatement) (swap : csSwappedFormStatement)
    (translate : csTranslatedFormStatement) (prod : csProductStatement) : csTermStatement := by
  intro d L hd hc C Q ψ b s n R m hC hQ hp hq hψ hb hs a ha h hh
  obtain ⟨hu, ht, hw, hr⟩ := hC.1 a ha
  have hok := radiusBound hd b s h R hb hs
    (((off b s a.offsets).2 h |>.mp hh).imp (hr _) (hr _))
  obtain ⟨U, hv, hm, hk, he⟩ := ((hc.2 Q _ n (2*R) hQ).2.2 hp).2 h
  have hmass : U.mass ≤ tailRate d (4*m) :=
    hm.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq)
      (Nat.cast_nonneg _))
  have hsuf := swap moveEq b s h n R m _ _ _ U hok hq hv hk hmass
  have hsuf' : Rep n (localRad m R) (chainWidth Q) (tailRate d (4*m))
      (fun σ z => shifted Q b s σ true z (z+h)) := by
    simpa only [he, shifted] using hsuf
  have hdiff := atom moveEq b s h n R m _ a hok hu ht hw hr
  have htr := translate hd h n R m ψ hok.1 hψ
  exact prod _ _ _ _ _ _ _ _ (prod _ _ _ _ _ _ _ _ hdiff hsuf') htr

theorem csLocalize_of_terms (off : csOffsetsStatement) (atom : csAtomChangeStatement)
    (terms : csTermStatement) (sumH : csOffsetSumStatement) (sumA : csAtomSumStatement)
    (regroup : csRegroupStatement) : csLocalizeStatement := by
  intro d L hd hc C Q ψ b s n R m hC hQ hp hq hψ hb hs
  rw [regroup off atom C Q ψ b s n (2*R) hC.1]
  refine sumA _ _ _ C b s _ (groupTerm Q ψ b s) (by unfold tailRate; positivity) hC.2 ?_ ?_
  · intro a ha
    exact (off b s a.offsets).1.trans (Nat.mul_le_mul_left 2 (hC.1 a ha).2.2.1)
  intro a ha
  exact sumH _ _ _ _ _ (term Q ψ b s a) (terms hd hc C Q ψ b s n R m hC hQ hp hq hψ hb hs a ha)

theorem csOdd_of_reflection (form : csReflectFormStatement) (conv : csReflectConvStatement)
    (chain : csReflectChainStatement) (conj : csConjugateStatement) : csOddStatement := by
  intro d L hd C Q ψ b s n R hC hQ hψ σ z
  let r := b+b+s
  have hr := chain form conv hd Q r n R hQ
  have ho := (form ψ r).1 hψ
  unfold action act
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.subLeft (z+z)) _ _ ?_
  intro y
  change _ = - (deltaMat C.value b s σ (shifted Q b s σ true) z (z+z-y) * ψ.value σ (z+z-y))
  have hcon : turn b s y (flipped σ (z+z+r)) = flipped (turn b s (z+z-y) σ) (z+z+r) :=
    conj b s z y σ
  unfold deltaMat shifted
  rw [hcon, hC σ z, hC _ z, hr, ho]
  dsimp [r]
  rw [add_sub_cancel_right, mul_neg]

end Parisi
