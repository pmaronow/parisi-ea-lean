module
public import Parisi.GuerraFinite.Statements.Images
public import Mathlib.Probability.ProductMeasure

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory ProbabilityTheory Parisi Parisi.Cascade

noncomputable section

private abbrev selF {r : ℕ} (S : GFCut r) : Finset (Σ i : Fin r, Branches (i.val + 1)) :=
  (Finset.univ : Finset (Fin r)).sigma S

private def selNodeEquiv (V : Type) {r : ℕ} (S : GFCut r) :
    GFNodes S × V ≃ (↥(selF S) × V) where
  toFun n := (⟨⟨n.1.1, n.1.2.val⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, n.1.2.2⟩⟩, n.2)
  invFun k := (⟨k.1.1.1, ⟨k.1.1.2, (Finset.mem_sigma.1 k.1.2).2⟩⟩, k.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def selPc (V : Type) (r : ℕ) :
    GFMarks V r → ((Σ i : Fin r, Branches (i.val + 1)) → V → ℝ) :=
  fun z p => z p.1 p.2

private def selRst (V : Type) {r : ℕ} (S : GFCut r) :
    ((Σ i : Fin r, Branches (i.val + 1)) → V → ℝ) → (↥(selF S) → V → ℝ) :=
  fun x k => x k.1

private def selPc2 (V : Type) {r : ℕ} (S : GFCut r) :
    (↥(selF S) → V → ℝ) → (↥(selF S) × V → ℝ) :=
  fun y k => y k.1 k.2

private def selPsi (V : Type) {r : ℕ} (S : GFCut r) :
    (↥(selF S) × V → ℝ) → (GFNodes S × V → ℝ) :=
  fun g n => g (selNodeEquiv V S n)

private lemma measurable_selPc (V : Type) (r : ℕ) : Measurable (selPc V r) :=
  Measurable.of_eval fun (p : Σ i : Fin r, Branches (i.val + 1)) =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

private lemma measurable_selRst (V : Type) {r : ℕ} (S : GFCut r) : Measurable (selRst V S) :=
  Measurable.of_eval fun (k : ↥(selF S)) => measurable_pi_apply k.1

private lemma measurable_selPc2 (V : Type) {r : ℕ} (S : GFCut r) : Measurable (selPc2 V S) :=
  Measurable.of_eval fun (k : ↥(selF S) × V) =>
    (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)

private lemma measurable_selPsi (V : Type) {r : ℕ} (S : GFCut r) : Measurable (selPsi V S) :=
  Measurable.of_eval fun (n : GFNodes S × V) => measurable_pi_apply (selNodeEquiv V S n)

private lemma selEq (V : Type) (r : ℕ) {S : GFCut r} :
    gfSelect (V := V) S = selPsi V S ∘ selPc2 V S ∘ selRst V S ∘ selPc V r := by
  funext z n
  rfl

private lemma gfSelect_measurable (V : Type) (r : ℕ) (S : GFCut r) :
    Measurable (gfSelect (V := V) S) := by
  rw [selEq]
  exact (measurable_selPsi V S).comp
    ((measurable_selPc2 V S).comp ((measurable_selRst V S).comp (measurable_selPc V r)))

private lemma gfSelect_map (V : Type) (r : ℕ) (S : GFCut r) :
    (gfNoise V r).map (gfSelect (V := V) S) = (iid (GFNodes S × V)).toMeasure := by
  have hN : gfNoise V r = Measure.infinitePi (fun i : Fin r =>
      Measure.infinitePi (fun _ : Branches (i.val + 1) => (iid V).toMeasure)) := rfl
  have hμ : (iid V).toMeasure = Measure.infinitePi (fun _ : V => gaussianReal 0 1) := rfl
  have hiid : (iid (GFNodes S × V)).toMeasure =
      Measure.infinitePi (fun _ : GFNodes S × V => gaussianReal 0 1) := rfl
  have h1 : (gfNoise V r).map (selPc V r) =
      Measure.infinitePi (fun _ : (Σ i : Fin r, Branches (i.val + 1)) => (iid V).toMeasure) := by
    rw [hN]
    exact Measure.infinitePi_map_piCurry_symm (ι := Fin r) (κ := fun i => Branches (i.val + 1))
      (X := fun _ _ => V → ℝ) (μ := fun _ _ => (iid V).toMeasure)
  have h2 : (Measure.infinitePi
      (fun _ : (Σ i : Fin r, Branches (i.val + 1)) => (iid V).toMeasure)).map (selRst V S) =
      Measure.infinitePi (fun _ : ↥(selF S) => (iid V).toMeasure) :=
    (Measure.infinitePi_map_restrict
      (μ := fun _ : (Σ i : Fin r, Branches (i.val + 1)) => (iid V).toMeasure)
      (I := selF S)).trans
      (Measure.infinitePi_eq_pi (μ := fun _ : ↥(selF S) => (iid V).toMeasure)).symm
  have h3 : (Measure.infinitePi (fun _ : ↥(selF S) => (iid V).toMeasure)).map (selPc2 V S) =
      Measure.infinitePi (fun _ : ↥(selF S) × V => gaussianReal 0 1) := by
    rw [hμ]
    exact Measure.infinitePi_map_curry_symm (ι := ↥(selF S)) (κ := V) (X := ℝ)
      (μ := fun _ _ => gaussianReal 0 1)
  have h4 : (Measure.infinitePi (fun _ : ↥(selF S) × V => gaussianReal 0 1)).map (selPsi V S) =
      Measure.infinitePi (fun _ : GFNodes S × V => gaussianReal 0 1) :=
    Measure.infinitePi_map_piCongrLeft (μ := fun _ : GFNodes S × V => gaussianReal 0 1)
      (selNodeEquiv V S).symm
  have hPc := measurable_selPc V r
  have hRst := measurable_selRst V S
  have hPc2 := measurable_selPc2 V S
  have hPsi := measurable_selPsi V S
  rw [selEq, ← Measure.map_map hPsi (hPc2.comp (hRst.comp hPc)),
    ← Measure.map_map hPc2 (hRst.comp hPc), ← Measure.map_map hRst hPc,
    h1, h2, h3, h4, hiid]

public theorem GFSelect : Parisi.GFSelectStatement := by
  unfold Parisi.GFSelectStatement
  intro V r S
  exact ⟨gfSelect_measurable V r S, gfSelect_map V r S⟩

end

end Parisi.GuerraFinite.Proofs
