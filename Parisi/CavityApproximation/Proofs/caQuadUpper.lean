module
public import Parisi.CavityApproximation.Statements.LimitDerivative

namespace Parisi.CavityApproximation.Proofs

open Set

private theorem caQuad_hasDerivAt (x s : ℝ) :
    HasDerivAt (fun t : ℝ => (t - x) ^ 2 / 2) (s - x) s := by
  have h := (((hasDerivAt_id s).sub_const x).pow 2).div_const 2
  exact h.congr_deriv (by norm_num [id])

private theorem caAux_hasDerivAt {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x s : ℝ) :
    HasDerivAt (fun t : ℝ => f t - (t - x) ^ 2 / 2) (deriv f s - (s - x)) s :=
  (hf s).hasDerivAt.sub (caQuad_hasDerivAt x s)

private theorem caAux_differentiable {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    Differentiable ℝ (fun t : ℝ => f t - (t - x) ^ 2 / 2) :=
  fun s => (caAux_hasDerivAt hf x s).differentiableAt

private theorem caAux_antitoneOn {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ)
    (hd : ∀ s, x ≤ s → deriv f s ≤ s - x) :
    AntitoneOn (fun t : ℝ => f t - (t - x) ^ 2 / 2) (Ici x) := by
  have hgd := caAux_differentiable hf x
  refine antitoneOn_of_deriv_nonpos (convex_Ici x) hgd.continuous.continuousOn
    hgd.differentiableOn ?_
  intro s hs
  rw [interior_Ici] at hs
  have hxs : x ≤ s := le_of_lt hs
  have h1 := hd s hxs
  rw [(caAux_hasDerivAt hf x s).deriv]
  linarith

public theorem caQuadUpper : Parisi.caQuadUpperStatement := by
  unfold Parisi.caQuadUpperStatement
  intro f x hf hd u hu
  have hanti := caAux_antitoneOn hf x hd
  have hmem1 : x ∈ Ici x := Set.mem_Ici.mpr le_rfl
  have hmem2 : x + u ∈ Ici x := Set.mem_Ici.mpr (by linarith)
  have key := hanti hmem1 hmem2 (by linarith)
  simp only at key
  have e1 : x + u - x = u := by ring
  have e2 : x - x = 0 := sub_self x
  rw [e1, e2] at key
  linarith

end Parisi.CavityApproximation.Proofs
