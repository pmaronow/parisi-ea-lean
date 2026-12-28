module
public import Parisi.ComparisonRecursion.Statements.Path

@[expose] public section
noncomputable section
open MeasureTheory Filter Set

namespace Parisi.ComparisonRecursion.Proofs

private theorem crPin_regime_two (d : Dim) (A m b n : ℕ)
    (h : Parisi.Spatial.regime d (A+1) m b n) :
    Parisi.Spatial.regime d (A+1) m b 2 := by
  unfold Parisi.Spatial.regime at h ⊢
  obtain ⟨hA1, hm4, -, hlog, -, hb⟩ := h
  refine ⟨hA1, hm4, by norm_num, hlog, ?_, hb⟩
  have h4 : 4 ≤ m ^ 4 := le_trans hm4 (Nat.le_self_pow (by norm_num) m)
  nlinarith [Nat.zero_le (A * m ^ 4)]

private theorem crPin_budget_mono (d : Dim) (D K : ℝ) (m : ℕ) (hDK : D ≤ K) :
    Parisi.Spatial.budget d D m ≤ Parisi.Spatial.budget d K m := by
  unfold Parisi.Spatial.budget
  have hd1 : (1:ℝ) ≤ (d.val : ℝ) := by exact_mod_cast d.pos
  have hexp : D / (m:ℝ) ≤ K / (m:ℝ) := by gcongr
  exact Real.rpow_le_rpow_of_exponent_le hd1 hexp

public theorem CRPinTwo : Parisi.CRPinTwoStatement := by
  unfold Parisi.CRPinTwoStatement
  intro hTP hMom p d L B c A K m n v R hCase b s hMove i

  obtain ⟨C, D, hDK, hpins⟩ := hCase.data.pins
  obtain ⟨hE, -⟩ := hCase.enlarged
  obtain ⟨hsum, -⟩ := hpins i B m 2 (crPin_regime_two d A m B.card (n+4*m) hE)

  obtain ⟨hFirst, hEq⟩ := hTP hCase.data.geo p d L hCase.data.base.aux b s m i
  have hpos : ∀ σ, 0 ≤ Parisi.crPower b s m (1,0) σ := fun σ => by
    unfold Parisi.crPower
    exact pow_nonneg (abs_nonneg _) _
  have h1 := hsum (Parisi.crPower b s m (1,0)) hFirst hpos

  have h3 := (hMom p d L c A K hCase.data m n v R hCase.num i).2 s hMove.ne hMove.rs
  have hX : Parisi.Spatial.expect p i ∅ (Parisi.crPower b s m (1,0)) ≤
      Parisi.Spatial.budget d K m ^ 2 * Real.rpow d.val (-(m:ℝ)) := by
    rw [hEq]
    exact h3
  have hBK : 0 ≤ Parisi.Spatial.budget d K m :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hBD : 0 ≤ Parisi.Spatial.budget d D m :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR : 0 ≤ Real.rpow d.val (-(m:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hY : 0 ≤ Parisi.Spatial.budget d K m ^ 2 * Real.rpow d.val (-(m:ℝ)) :=
    mul_nonneg (pow_nonneg hBK 2) hR
  have hmono := crPin_budget_mono d D K m hDK
  calc Parisi.Spatial.expect p i B (Parisi.crPower b s m (1,0))
      ≤ Parisi.Spatial.budget d D m *
          Parisi.Spatial.expect p i ∅ (Parisi.crPower b s m (1,0)) := h1
    _ ≤ Parisi.Spatial.budget d D m *
          (Parisi.Spatial.budget d K m ^ 2 * Real.rpow d.val (-(m:ℝ))) :=
        mul_le_mul_of_nonneg_left hX hBD
    _ ≤ Parisi.Spatial.budget d K m *
          (Parisi.Spatial.budget d K m ^ 2 * Real.rpow d.val (-(m:ℝ))) :=
        mul_le_mul_of_nonneg_right hmono hY
    _ = Parisi.Spatial.budget d K m ^ 3 * Real.rpow d.val (-(m:ℝ)) := by ring

end Parisi.ComparisonRecursion.Proofs
