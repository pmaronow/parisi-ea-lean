module
public import Parisi.PinSeries.Statements.Derivatives
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries

public section
open Set
namespace Parisi
open Contracts Spatial

theorem psDScoreBound_of_pairs (erase : PsDEraseStatement) (pair : PsDPairStatement)
    (total : PsDScoreSumStatement) : PsDScoreBoundStatement := by
  intro torus p d L x s n σ
  have facts := torus p d L
  exact total d L x s σ n (pair erase d L facts.1 (fun z => (facts.2.2.1 z).1) x s σ)

theorem psDTermFirst_of_score (first : PsDScoreFirstStatement) : PsDTermFirstStatement := by
  intro d L x s n U hU j
  induction j with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero, psDTerm] using hU
  | succ j ih =>
    simpa only [Nat.mul_succ, ← Nat.add_assoc, psDTerm] using first d L x s _ _ ih

theorem psDPath_of_tower (first : PsDTermFirstStatement)
    (tower : PsDTowerStatement) : PsDPathStatement := by
  intro exchange p d L i B x s n U hs hn hU
  obtain ⟨K, _, scoreLaw⟩ := exchange.1 p.t p.ht
  have step := (scoreLaw p rfl d L i B x s hs).1
  refine tower (along p i B x s U)
    (fun j θ => p.t^j * along p i B x s (psDTerm x s n U j) θ) ?_ ?_
  · funext θ
    simp only [pow_zero, one_mul, psDTerm]
  · intro j θ hθ
    have hj := step (n+2*j) _ (le_trans hn (Nat.le_add_right n (2*j))) (first d L x s n U hU j)
    simpa only [psDTerm, pow_succ, mul_assoc] using (hj.2.1 θ hθ).const_mul (p.t^j)

theorem psDPathBound_of_product (path : PsDPathStatement) (first : PsDTermFirstStatement)
    (scoreBound : PsDScoreBoundStatement) (product : PsDTermBoundStatement)
    (dom : PsDAlongStatement) : PsDPathBoundStatement := by
  intro exchange torus basics p d L i x s n U hs hn hU j θ hθ
  rw [(path exchange p d L i ∅ x s n U hs hn hU).2 j θ hθ]
  exact dom basics.2.2.1 basics.2.2.2.2 p d L i ∅ x s θ n (n+2*j) U _ _ _
    (basics.2.2.2.1 d L n U hU).1 (first d L x s n U hU j)
    (pow_nonneg p.ht.le j) (product d L x s (scoreBound torus p d L x s) n U j)

theorem psDUniform_of_decay (deriv : PsDPathBoundStatement) (sup : PsDSupStatement)
    (cancel : PsDCancelStatement) (poly : PsDPolynomialStatement)
    (combine : PsDCombineStatement) : PsDUniformStatement := by
  intro exchange torus basics binBound p C hC decay d L i B n U hn hU x s hs j
  obtain ⟨M, hM, hub⟩ := sup basics.2.2.1 basics.2.2.2.2 d L n U hU
  have hq : 1 ≤ psDOrder n j := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have square : Summable (fun k : ℕ => 1 / (1+(k:ℝ))^2) := by
    have h := (summable_nat_add_iff (f := fun k : ℕ => 1 / (k:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (Nat.lt_succ_self 1))
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using h
  refine ⟨_, square.mul_left (p.t^j * M * (psDGrowth n j * tailCost C B.card n 0 (psDOrder n j))),
    ?_⟩
  intro k θ hθ
  have hF := (basics.2.2.2.1 d L n U hU).2 B k
  have hd := deriv exchange torus basics p d L i x s (n+k) _ hs
    (le_trans hn (Nat.le_add_right n k)) hF j θ hθ
  have habs : (fun σ => |hits n k B σ * U σ|) = (fun σ => hits n k B σ * |U σ|) := by
    funext σ
    rw [abs_mul]
    simp only [hits]
    split <;> simp
  rw [habs] at hd
  exact combine C p.t M B.card n j k hC p.ht hM (poly cancel binBound C B.card n j k hC hn)
    _ _ _ hd (decay d L i B n U hn hU x s hs θ hθ k _ hq) (hub p i x s θ)

theorem psDSeries_of_interior (interior : PsDInteriorStatement)
    (endpoint : PsDEndpointStatement) : PsDSeriesStatement := by
  intro a f g hf hg base bound j
  have hd : ∀ (r k : ℕ), ∀ θ ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (psDWeighted a f r k) (psDWeighted a f (r+1) k θ) (Icc 0 1) θ :=
    fun r k θ hθ => (hf k r θ hθ).const_mul (a k)
  induction j with
  | zero => simpa only [psDWeighted, iteratedDerivWithin_zero] using base
  | succ j ih =>
    exact endpoint _ _ (fun k θ hθ => (hd (j+1) k θ hθ).continuousWithinAt)
      (fun θ hθ => (hg (j+1) θ hθ).continuousWithinAt) (bound (j+1))
      (interior _ _ _ _ (hd j) (hg j) ih (bound (j+1)))

theorem psDerivatives_of_path (path : PsDPathStatement) (uniform : PsDUniformStatement)
    (series : PsDSeriesStatement) : PsDerivativesStatement := by
  intro exchange torus basics binBound p C hC expansion decay d L i B n U hn hU x s hs θ hθ j
  exact series (bin n) (fun k => along p i ∅ x s (fun σ => hits n k B σ * U σ))
    (along p i B x s U)
    (fun k => (path exchange p d L i ∅ x s (n+k) _ hs (le_trans hn (Nat.le_add_right n k))
      ((basics.2.2.2.1 d L n U hU).2 B k)).1)
    (path exchange p d L i B x s n U hs hn hU).1
    (expansion d L i B n U hn hU x s hs)
    (uniform exchange torus basics binBound p C hC decay d L i B n U hn hU x s hs) j θ hθ

theorem psDerivatives_of_steps (first : PsDScoreFirstStatement)
    (erase : PsDEraseStatement) (pair : PsDPairStatement) (total : PsDScoreSumStatement)
    (product : PsDTermBoundStatement) (tower : PsDTowerStatement)
    (dom : PsDAlongStatement) (sup : PsDSupStatement)
    (cancel : PsDCancelStatement) (poly : PsDPolynomialStatement)
    (combine : PsDCombineStatement) (interior : PsDInteriorStatement)
    (endpoint : PsDEndpointStatement) : PsDerivativesStatement := by
  have labels := psDTermFirst_of_score first
  have path := psDPath_of_tower labels tower
  have deriv := psDPathBound_of_product path labels
    (psDScoreBound_of_pairs erase pair total) product dom
  exact psDerivatives_of_path path (psDUniform_of_decay deriv sup cancel poly combine)
    (psDSeries_of_interior interior endpoint)

end Parisi
