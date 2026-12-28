module
public import Parisi.MomentBound.Statements.Self

@[expose] public section
namespace Parisi
open Spatial

theorem mbCS_of_finite (cs : MbFiniteCSStatement) : MbCSStatement := by
  intro p d L i F Z law hf hz
  obtain ⟨w, hw, _, _, he⟩ := law
  have pair (x : Torus d L) := he (fun σ => F σ x * Z σ x)
    (fun σ τ h => congrArg₂ (· * ·) (hf x σ τ h) (hz x σ τ h))
  have sqF (x : Torus d L) := he (fun σ => F σ x ^ 2)
    (fun σ τ h => congrArg (· ^ 2) (hf x σ τ h))
  have sqZ (x : Torus d L) := he (fun σ => Z σ x ^ 2)
    (fun σ τ h => congrArg (· ^ 2) (hz x σ τ h))
  unfold mbPairing rms normSq
  simp only [pair, sqF, sqZ]
  exact cs d L w hw (fun x q => F (mbFill q) x) (fun x q => Z (mbFill q) x)

theorem mbHigh_of_shift : MbHighStatement := by
  intro p d L i hu high
  let S : Shift d L := ⟨0, unit d L, 0, 1⟩
  have ok : S.OK (unit d L) 2 1 :=
    ⟨hu.1, by change (0 : Torus d L) + 0 + unit d L = _; rw [add_zero, zero_add],
      hu.2.2.2.le.trans (Nat.zero_le 1), hu.2.1.le, Nat.zero_lt_succ 1, (show (1:ℕ) < 2 by decide),
      Nat.zero_ne_one⟩
  have h := (high.1 S (unit d L) 2 1 ok).2.1
  have hs : S.field = gradHi d L := by
    funext σ x
    change highField (unit d L) 0 1 σ (x + 0) = highField (unit d L) 0 1 σ x
    rw [add_zero]
  have hlen : lengthSq S.s = 1 := hu.2.2.1
  rw [hs, hlen, Real.sqrt_one, one_mul] at h
  exact h

theorem mbIter_of_node (small : MbSmallStatement) (phi : MbPhiStatement) : MbIterStatement := by
  intro p C d L m hu test hm hf
  have ok : (mbNode d L).OK (unit d L) 2 1 1 := by
    refine ⟨?_, small d L hu, (phi d L).2, le_rfl⟩
    intro F h
    simp [mbNode] at h
  have hd : (1:ℝ) ≤ d.val := by exact_mod_cast (show 1 ≤ d.val from d.property)
  have hv : ((1:ℕ):ℝ) ≤ Real.rpow d.val (1/8:ℝ) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hd (by positivity)
  have hj : len (mbNode d L).chain ≤ 4*m := by
    change 1 ≤ 4*m
    have hm' := hm.1
    omega
  exact test (mbNode d L) (unit d L) m 2 1 1 (by decide) le_rfl hu.2.1.le ok hj hm hv
    .auxiliary (mbPower d L m) hf

theorem mbSelf_of_children (rows : MbRowsStatement) (law : MbLawStatement)
    (first : MbFirstStatement) (tests : MbTestsStatement)
    (small : MbSmallStatement) (phi : MbPhiStatement) (actFact : MbApplyStatement)
    (splitFact : MbSplitStatement) (cs : MbFiniteCSStatement) (xi : MbXiStatement)
    (weight : MbWeightedStatement) (collect : MbCollectStatement) : MbSelfStatement := by
  intro geo p C d L m hc facts chain high iter hm hg
  obtain ⟨hat, hM, ho, hr⟩ := tests geo p d L .auxiliary m facts hm.1
  obtain ⟨hx, hf, hz⟩ := first d L
  have hl := law p d L facts .auxiliary ∅
  have hu := (rows geo d L).1
  have hs := splitFact p d L .auxiliary m hl hm.1 hat hx hz (actFact d L (phi d L).1 chain)
  have hi := mbIter_of_node small phi p C d L m hu iter hm (hf m)
  have hb := mbCS_of_finite cs p d L .auxiliary _ _ hl (hf m) hz
  have hh := (mbHigh_of_shift p d L .auxiliary hu high).trans hg
  exact ⟨hM, collect C d m _ _ _ _ hm.1 hM hs hi (weight p d L m ho hr hg)
    (xi C m hc hm.1) (hb.trans (mul_le_mul hr hh (Real.sqrt_nonneg _) (by positivity)))⟩

end Parisi
