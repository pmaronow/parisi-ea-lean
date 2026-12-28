module
public import Parisi.ComparisonRecursion.Statements.Expect

namespace Parisi.ComparisonRecursion.Proofs

public theorem CRSupremum : Parisi.CRSupremumStatement := by
  unfold Parisi.CRSupremumStatement Parisi.crSup Spatial.discrepancyFacts Parisi.crDiff
  intro p d L B hL

  have first_of : ∀ (n v R : ℕ) (F : Spatial.Test d L),
      Spatial.AdmissibleTest n v R F → Spatial.First n F := by
    intro n v R F h
    obtain ⟨_, Z, _, _, hAt⟩ := h
    unfold Spatial.First
    intro σ τ hστ
    exact hAt σ τ (fun i hi x _ => congrFun (hστ i hi) x)

  have unit_bd : ∀ (i : Spatial.System) (n v R : ℕ) (F : Spatial.Test d L),
      Spatial.AdmissibleTest n v R F → |Spatial.expect p i B F| ≤ 1 := by
    intro i n v R F h
    exact (hL i).unit n F (first_of n v R F h) (by obtain ⟨hU, _⟩ := h; exact hU)

  have hb : ∀ (n v R : ℕ) (F : Spatial.Test d L), Spatial.AdmissibleTest n v R F →
      |Spatial.expect p .original B F - Spatial.expect p .auxiliary B F| ≤ 2 := by
    intro n v R F h
    have h1 := abs_le.mp (unit_bd .original n v R F h)
    have h2 := abs_le.mp (unit_bd .auxiliary n v R F h)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hbdd : ∀ (n v R : ℕ), BddAbove
      {e : ℝ | ∃ F : Spatial.Test d L, Spatial.AdmissibleTest n v R F ∧
        e = |Spatial.expect p .original B F - Spatial.expect p .auxiliary B F|} := by
    intro n v R
    refine ⟨2, ?_⟩
    rintro e ⟨F, hF, rfl⟩
    exact hb n v R F hF

  have hz : ∀ (n v R : ℕ), Spatial.AdmissibleTest n v R (fun _ : Spatial.Config d L => (0:ℝ)) := by
    intro n v R
    unfold Spatial.AdmissibleTest
    refine ⟨fun σ => by simp, ∅, by simp, by simp, fun σ τ _ => rfl⟩
  have hnonneg : ∀ (n v R : ℕ), 0 ≤ Spatial.discrepancy p B n v R := by
    intro n v R
    unfold Spatial.discrepancy
    apply Real.sSup_nonneg
    rintro e ⟨F, _, rfl⟩
    exact abs_nonneg _
  have hle2 : ∀ (n v R : ℕ), Spatial.discrepancy p B n v R ≤ 2 := by
    intro n v R
    unfold Spatial.discrepancy
    apply Real.sSup_le
    · rintro e ⟨F, hF, rfl⟩
      exact hb n v R F hF
    · norm_num
  have hmem : ∀ (n v R : ℕ) (F : Spatial.Test d L), Spatial.AdmissibleTest n v R F →
      |Spatial.expect p .original B F - Spatial.expect p .auxiliary B F|
        ≤ Spatial.discrepancy p B n v R := by
    intro n v R F hF
    unfold Spatial.discrepancy
    exact le_csSup (hbdd n v R) ⟨F, hF, rfl⟩

  have hadm_mono : ∀ (n v R n' v' R' : ℕ) (F : Spatial.Test d L), n ≤ n' → v ≤ v' → R ≤ R' →
      Spatial.AdmissibleTest n v R F → Spatial.AdmissibleTest n' v' R' F := by
    intro n v R n' v' R' F hn hv hR h
    unfold Spatial.AdmissibleTest at h ⊢
    obtain ⟨hU, Z, hZc, hZr, hZA⟩ := h
    refine ⟨hU, Z, le_trans hZc hv, fun x hx => le_trans (hZr x hx) hR, ?_⟩
    intro σ τ hστ
    exact hZA σ τ (fun i hi x hx => hστ i (lt_of_lt_of_le hi hn) x hx)
  have hmono : ∀ (n v R n' v' R' : ℕ), n ≤ n' → v ≤ v' → R ≤ R' →
      Spatial.discrepancy p B n v R ≤ Spatial.discrepancy p B n' v' R' := by
    intro n v R n' v' R' hn hv hR
    unfold Spatial.discrepancy
    refine csSup_le_csSup (hbdd n' v' R') ⟨_, _, hz n v R, rfl⟩ ?_
    rintro e ⟨F, hF, rfl⟩
    exact ⟨F, hadm_mono n v R n' v' R' F hn hv hR hF, rfl⟩
  refine ⟨fun n v R => ⟨hmem n v R, hnonneg n v R, hle2 n v R, hmono n v R⟩, ?_⟩
  intro n v R a h
  unfold Spatial.discrepancy
  refine csSup_le ⟨_, _, hz n v R, rfl⟩ ?_
  rintro e ⟨F, hF, rfl⟩
  exact h F hF

end Parisi.ComparisonRecursion.Proofs
