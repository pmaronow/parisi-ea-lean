module
public import Parisi.TaylorExpansion.Statements.Conclusion
public import Parisi.TaylorExpansion.Statements.Forms
public import Parisi.TaylorExpansion.Statements.Expectation

public section
namespace Parisi
open Spatial Contracts Filter

theorem tayPrice_of_absorption (absorb : TayAbsorptionStatement)
    (combine : TayPinChangeStatement) : TayPriceStatement := by
  intro C D A hc hd ha
  let H : ℝ := (A:ℝ)^2 * (1+8*C)
  refine ⟨max D H, hd.trans_le (le_max_left _ _), ?_⟩
  intro p d L i m b n hr
  obtain ⟨_, hm, hn, hdim, hslots, hcard⟩ := hr
  have ha' : (1:ℝ) ≤ A := by exact_mod_cast ha
  have hd' : 0 < (d.val:ℝ) := Nat.cast_pos.mpr d.property
  apply combine p d L D H (max D H) _ i m (le_max_left _ _) (le_max_right _ _) _ hm
  exact absorb C A d.val m b n hc ha' hd' hm hn hdim (by exact_mod_cast hcard)
    (by exact_mod_cast hslots)

theorem tayPrepared_of_steps (jets : TayJetsStatement) (forms : TayFormsStatement)
    (growth : TayGrowthStatement) (linear : TayLinearStatement) (slots : TaySlotsStatement)
    (stationary : TayStationaryStatement) (evaluate : TayEvaluatesStatement)
    (free : TayFreeErrorStatement) (pin : TayPinErrorStatement) : TayPreparedStatement := by
  intro scoreInput seriesInput chains aux spectrum geom p
  obtain ⟨c, _, hs⟩ := scoreInput.1 p.t p.ht
  obtain ⟨q, _, hq, _⟩ := seriesInput p
  obtain ⟨C, hc, hw⟩ := jets p
  refine ⟨2*C, one_le_mul_of_one_le_of_one_le one_le_two hc, ?_⟩
  apply (spectrum.and chains.2.1).mono
  rintro d ⟨hspec, hchain⟩ L
  have ha := aux p d L
  have hl := linear p d L ha
  have hf := forms geom d L
  have ht := stationary geom p d L ha
  have hslots := slots d L
  refine ⟨?_, evaluate geom p d L (hspec L) hslots hl ht, free p d L hslots,
    pin p d L hslots hl ht, hchain L, hf, hslots⟩
  intro N m n v R b s ho
  obtain ⟨W, valid, endpoint⟩ := hw m n ho.1 ho.2.1
  obtain ⟨E, P, ok, localP, valP, outP⟩ :=
    growth geom d L (hspec L) (hchain L) hf N m n v R b s ho C W hc valid
  exact ⟨E, P, W, ok, localP, valP, funext fun σ => funext (outP σ),
    endpoint d L c q (hs p rfl d L) (hq d L) hl⟩

theorem tayFreeFacts_of_errors (massChange : TayMassChangeStatement)
    (tailChange : TayTailChangeStatement) : TayFreeFactsStatement := by
  intro p d L c C X hc hcc hx hxc ready tails N m n v R b s ho
  obtain ⟨seed, evaluate, free, _⟩ := ready
  obtain ⟨E, P, W, ok, hp, hP, outP, endp⟩ := seed N m n v R b s ho
  refine ⟨E, (massChange X C hx hxc d L E N _ m n R ok).1, ?_⟩
  intro i F hF
  have he := free c i (tails i) N m n v R b s F P W ho hF endp hP
  have eq := (evaluate X E N _ m n v R P ho.2.2.2.2.2.2.1 ok hp.1 outP i).1 F hF
  rw [sub_sub, ← eq]
  exact he.trans (tailChange p d L c C i F m n _ R hc hcc ho.2.1 hF
    ((abs_nonneg _).trans he))

theorem tayPinnedFacts_of_errors (massChange : TayMassChangeStatement)
    (correction : TayCorrectionStatement) : TayPinnedFactsStatement := by
  intro geom p d L C X D J A hx hxc price ready tails N m n v R b s B F ho
  obtain ⟨seed, evaluate, _, pin, chain, forms, slots⟩ := ready
  obtain ⟨E, P, W, ok, hp, hP, outP, endp⟩ := seed N m n v R b s ho.1
  obtain ⟨U, hu, width, massBound, err⟩ :=
    correction geom d L chain forms N A m n v R b s B F ho X P hx hp
  let T : Expansion d L := { E with correction := U }
  obtain ⟨ok', costs⟩ := massChange X C hx hxc d L E N _ m n R ok
  refine ⟨T, ok', hu, width, massBound.trans
    (mul_le_mul_of_nonneg_left costs (Nat.cast_nonneg _)), ?_⟩
  intro i
  have hF := slots.1 F n R ho.2.2.2.1.1
  have eq := (evaluate X T N _ m n v R P ho.1.2.2.2.2.2.2.1 ok hp.1 outP i).2 B F hF hu
  rw [← eq]
  exact (pin D A i (tails i) N m n v R b s B F P U W _ ho endp hp.1 hP hu err).trans
    (price p d L i m B.card n ho.2.2.1.1)

end Parisi
