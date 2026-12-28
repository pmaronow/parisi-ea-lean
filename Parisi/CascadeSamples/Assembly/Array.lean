module
public import Parisi.CascadeSamples.Statements.Array

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
namespace Parisi.CascadeSamples

theorem patch_of_prefix (hp : PrefixStatement) (hd : DepthStatement) : PatchStatement := by
  intro r q σ
  funext i j
  change (if i = j then signed 1 else signed
    (depthValue q ((label r).symm (σ i)) ((label r).symm (σ j)))).val =
    if i = j then 1 else height q (labeledCommonDepth r (σ i) (σ j))
  split
  · simp [signed]
  · rw [hd r q _ _ _ (labeledCommonDepth_le r _ _) (hp r (σ i) (σ j))]
    exact congrArg Subtype.val (Set.projIcc_of_mem _ (embed (point q _)).property)

theorem geometry_of_patch (hp : PatchStatement) (hg : PatchGramStatement)
    (ht : GramTransferStatement) (hs : SupportedStatement) (he : ExchangeStatement) :
    GeometryStatement := by
  intro r b q hq hm
  have h := hs r b q hm (fun σ => ht _ ((hp r q σ).symm ▸ hg r q hq σ))
  exact ⟨⟨h.mono (fun _ hR => hR.1), he r b q hm⟩, h.mono (fun _ hR => hR.2)⟩

theorem event_of_patch (hp : PatchStatement) : EventStatement := by
  intro r b q hb
  apply ((cascade_scalar_gg r b hb (height q)).patchDiagonal 1).congr_ae
  exact ae_of_all _ (fun σ => (hp r q σ).symm)

theorem identity_of_residual (hp : PatchStatement) (hr : ResidualStatement)
    (hs : EraseStatement) (he : EvaluationStatement) : IdentityStatement := by
  intro r b q hb hm n hn F f
  let X := fun R : Arr => F (block n R)
  let y := fun (i : ℕ) (R : Arr) => f (R 0 i)
  have hX : Continuous X := F.continuous.comp (by unfold block; fun_prop)
  have hy (i : ℕ) : Continuous (y i) := f.continuous.comp (by fun_prop)
  have t := he r b q hm
  have hxy (i : ℕ) := (t (fun R => X R * y i R) (hX.mul (hy i))).2.2
  change (n : ℝ) * (∫ R, X R * y n R ∂(drawLaw r b q).toMeasure) =
    (∫ R, X R ∂(drawLaw r b q).toMeasure) * (∫ R, y 1 R ∂(drawLaw r b q).toMeasure) +
    ∑ i ∈ Finset.Ico 1 n, ∫ R, X R * y i R ∂(drawLaw r b q).toMeasure
  rw [(t X hX).2.2, (t (y 1) (hy 1)).2.2, ← hs n hn]
  simp_rw [hxy]
  exact (sub_eq_iff_eq_add'.mp (sub_eq_zero.mp (hr r b q hb (hp r q) n hn F f)))

end Parisi.CascadeSamples
