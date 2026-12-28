module
public import Parisi.AuxPath.Statements.Walk

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma measurable_cons_pair (A : Type) [MeasurableSpace A] (n : ℕ) :
    Measurable (fun p : A × (Fin n → A) => (Fin.cons p.1 p.2 : Fin (n + 1) → A)) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  induction i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using measurable_fst
  | succ k =>
    simp only [Fin.cons_succ]
    exact (measurable_pi_apply k).comp measurable_snd

private lemma markRec_measurable_param (r : ℕ) :
    ∀ (A T : Type) [MeasurableSpace A] [MeasurableSpace T] (m : Fin r → ℝ)
      (ν : Fin r → Parisi.Law T) (X : A × (Fin r → T) → ℝ), Measurable X →
      Measurable (fun a : A => Parisi.Cascade.markRec r m ν (fun w => X (a, w))) := by
  induction r with
  | zero =>
    intro A T _ _ m ν X hX
    show Measurable (fun a : A => X (a, Fin.elim0))
    exact hX.comp (measurable_id.prodMk measurable_const)
  | succ r ih =>
    intro A T _ _ m ν X hX
    have hX' : Measurable (fun q : (A × T) × (Fin r → T) => X (q.1.1, Fin.cons q.1.2 q.2)) :=
      hX.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_cons_pair T r).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hG : Measurable (fun p : A × T => Real.exp (m 0 *
        Parisi.Cascade.markRec r (Fin.tail m) (Fin.tail ν)
          (fun z => X (p.1, Fin.cons p.2 z)))) :=
      (measurable_const.mul (ih (A × T) T (Fin.tail m) (Fin.tail ν) _ hX')).exp
    have hI : Measurable (fun a : A => ∫ y, Real.exp (m 0 *
        Parisi.Cascade.markRec r (Fin.tail m) (Fin.tail ν)
          (fun z => X (a, Fin.cons y z))) ∂(ν 0).toMeasure) :=
      (hG.stronglyMeasurable.integral_prod_right' (ν := (ν 0).toMeasure)).measurable
    show Measurable (fun a : A => Real.log (∫ y, Real.exp (m 0 *
        Parisi.Cascade.markRec r (Fin.tail m) (Fin.tail ν)
          (fun z => X (a, Fin.cons y z))) ∂(ν 0).toMeasure) / m 0)
    exact (hI.log).div_const (m 0)

private lemma measurable_pos_coord {d : Parisi.Dim} {L : Parisi.Side} {j : ℕ} (s : ℝ)
    (x : Parisi.Spatial.Vec d L) (x' : Parisi.Torus d L) :
    Measurable (fun p : Parisi.Spatial.Vec d L × (Fin j → Parisi.Spatial.Vec d L) =>
      Parisi.AuxPath.posAt s (Parisi.AuxPath.advance s x p.1) p.2 j x') := by
  have h1 : Measurable (fun p : Parisi.Spatial.Vec d L × (Fin j → Parisi.Spatial.Vec d L) =>
      p.1 x') :=
    (measurable_pi_apply x').comp measurable_fst
  have h2 : Measurable (fun p : Parisi.Spatial.Vec d L × (Fin j → Parisi.Spatial.Vec d L) =>
      ∑ i : Fin j, if i.val < j then p.2 i x' else 0) := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact Measurable.ite (MeasurableSet.const _)
      ((measurable_pi_apply x').comp ((measurable_pi_apply i).comp measurable_snd))
      measurable_const
  show Measurable (fun p : Parisi.Spatial.Vec d L × (Fin j → Parisi.Spatial.Vec d L) =>
      (x x' + s * Real.sqrt (Parisi.Spatial.delta d) * p.1 x') +
        s * Real.sqrt (Parisi.Spatial.delta d) *
          ∑ i : Fin j, if i.val < j then p.2 i x' else 0)
  exact (measurable_const.add (measurable_const.mul h1)).add (measurable_const.mul h2)

private lemma measurable_energy {d : Parisi.Dim} {L : Parisi.Side} {j : ℕ}
    (H : Parisi.AuxPath.Cube d L → ℝ) (s : ℝ) (x : Parisi.Spatial.Vec d L)
    (F : Parisi.AuxPath.Pay d L (j + 1)) (t : ℝ)
    (hF : Measurable (Function.uncurry F)) (σ : Parisi.AuxPath.Cube d L) :
    Measurable (fun p : Parisi.Spatial.Vec d L × (Fin j → Parisi.Spatial.Vec d L) =>
      Parisi.AuxPath.endEnergy H
        (Parisi.AuxPath.posAt s (Parisi.AuxPath.advance s x p.1) p.2 j) σ +
        t * F (Fin.cons p.1 p.2) σ) := by
  have hF' : Measurable (fun p : Parisi.Spatial.Vec d L × (Fin j → Parisi.Spatial.Vec d L) =>
      F (Fin.cons p.1 p.2) σ) :=
    hF.comp ((measurable_cons_pair (Parisi.Spatial.Vec d L) j).prodMk measurable_const)
  unfold Parisi.AuxPath.endEnergy Parisi.Spatial.twist
  refine (measurable_const.add (Finset.measurable_sum _ (fun x' _ => ?_))).add
    (measurable_const.mul hF')
  exact (measurable_const.mul (measurable_pos_coord s x x')).mul measurable_const

private lemma measurable_payout {d : Parisi.Dim} {L : Parisi.Side} {j : ℕ}
    (H : Parisi.AuxPath.Cube d L → ℝ) (s : ℝ) (x : Parisi.Spatial.Vec d L)
    (F : Parisi.AuxPath.Pay d L (j + 1)) (t : ℝ)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : Parisi.Spatial.Vec d L × (Fin j → Parisi.Spatial.Vec d L) =>
      Parisi.AuxPath.payout H s (Parisi.AuxPath.advance s x p.1)
        (Parisi.AuxPath.tailPay F p.1) t p.2) := by
  unfold Parisi.AuxPath.payout Parisi.partition
  refine Measurable.log (Finset.measurable_sum _ (fun σ _ => ?_))
  exact (measurable_energy H s x F t hF σ).exp

public theorem auxPathCurveMeas : Parisi.auxPathCurveMeasStatement := by
  unfold Parisi.auxPathCurveMeasStatement
  intro d L H s x j F b hF t
  have hmeas : Measurable (Function.uncurry F) := hF.2.1
  exact markRec_measurable_param j (Parisi.Spatial.Vec d L) (Parisi.Spatial.Vec d L)
    (fun i => Parisi.AuxPath.m d (j - i.val)) (fun _ => Parisi.iid (Parisi.Torus d L))
    (fun p => Parisi.AuxPath.payout H s (Parisi.AuxPath.advance s x p.1)
      (Parisi.AuxPath.tailPay F p.1) t p.2)
    (measurable_payout H s x F t hmeas)

end Parisi.AuxPath.Proofs
