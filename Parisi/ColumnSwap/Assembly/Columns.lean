module
public import Parisi.ColumnSwap.Statements.Columns
public import Parisi.ColumnSwap.Assembly.Schur

public section
namespace Parisi
open Spatial ColumnSwap

theorem csTelescope_of_cons (push : csPushPiecesStatement) (step : csConsDiffStatement) :
    csTelescopeStatement := by
  intro d L J b s σ
  induction J with
  | nil =>
    have h : column [] b s σ = matrix [] σ := rfl
    rw [h, sub_self]
    simp [cuts, pieces]
  | cons f J ih =>
    rw [step, ih, ← push]
    cases f <;> simp [cuts, pieces]

theorem csContract_of_bounds : csContractStatement := by
  intro d L hs hc J r n R hJ σ
  have h := ((hc.2 J r n R hJ).2.1 σ).1
  refine ⟨zero_le_one, fun v => (h.2 v).trans ?_⟩
  have hq := pow_le_one₀ hs.1 hs.2.1 (n := len J)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hq 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem csPieceDiff_of_distrib : csPieceDiffStatement := by
  intro d L b s σ c
  funext x y
  simp only [piece, Pi.sub_apply, Spatial.mul, deltaMat, mul_sub, Finset.sum_sub_distrib]

theorem csPieceBounds_of_cut (widths : csCutWidthsStatement) (shape : csCutShapeStatement)
    (contract : csContractStatement) (suffix : csSuffixStatement) (norm : csCutNormStatement)
    (diffEq : csPieceDiffStatement) : csPieceBoundsStatement := by
  intro d L hs hc J b s n R j he hJ hj σ c hmem
  obtain ⟨hl, hm, _, hr, hp, hle, _⟩ := shape J _ n R c ((widths J).2 c hmem) he hJ
  have hP := contract hs hc c.left _ n R hl σ
  have hQ := suffix hc c.right _ n R j hr hp (hle.trans hj) b s σ
  constructor
  · exact (norm n R c.mid b s σ _ _ (tailRate d j) hm hP
      (by unfold tailRate; positivity) (fun z y => (hQ z y).1)).1
  · rw [diffEq]
    exact (norm n R c.mid b s σ _ _ (dropRate d L j) hm hP
      (by unfold dropRate; positivity) (fun z y => (hQ z y).2)).1

theorem csSumDiff_of_list : csSumDiffStatement := by
  intro d L l b s σ
  unfold pieces
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    abel

theorem csTotals_of_pieces (widths : csCutWidthsStatement) (tel : csTelescopeStatement)
    (bounds : csPieceBoundsStatement) (tri : csTriangleStatement) (sumOp : csOpSumStatement)
    (diffEq : csSumDiffStatement) : csTotalsStatement := by
  intro d L hs hc J b s n R j he hJ hj σ
  have h := bounds hs hc J b s n R j he hJ hj σ
  rw [tel, diffEq, ← (widths J).1]
  exact ⟨sumOp tri _ (piece b s σ false) _ (by unfold tailRate; positivity)
    (fun c hm => (h c hm).1), sumOp tri _ _ _ (by unfold dropRate; positivity)
    (fun c hm => (h c hm).2)⟩

theorem csColumns_of_totals (totals : csTotalsStatement) (tri : csTriangleStatement)
    (row : csOpRowStatement) (perturb : csPerturbStatement) (small : csSmallPowerStatement)
    (rates : csColumnRatesStatement) (empty : csEmptyStatement) : csColumnsStatement := by
  intro d L hs hc J b s n v R _ he hJ hw hsmall σ
  by_cases hz : len J = 0
  · exact empty J b s he hz σ
  have hj := Nat.pos_of_ne_zero hz
  obtain ⟨h₁, h₂⟩ := small d _ v _ hs hw hsmall hj
  obtain ⟨ha, hb⟩ := rates d _ _ hs hj h₁ h₂
  obtain ⟨hop, hrow⟩ := (hc.2 J _ n R hJ).2.1 σ
  exact perturb tri row _ _ _ _ _ _ _ hop hrow
    (totals hs hc J b s n R _ he hJ le_rfl σ).1 ha hb

end Parisi
