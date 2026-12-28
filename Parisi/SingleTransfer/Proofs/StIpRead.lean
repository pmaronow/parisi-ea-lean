module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi Parisi.ST.Ip

variable {d : Dim} {L : Side}

private lemma measurable_pathMarks_fixed (α : Parisi.Spatial.Leaves d) :
    Measurable (fun m : Parisi.Cascade.Marks (Parisi.Spatial.depth d) (Parisi.Spatial.Vec d L) =>
      Parisi.Cascade.pathMarks α m) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact (measurable_pi_apply (Parisi.Cascade.child α i)).comp (measurable_pi_apply i)

private lemma measurable_marks_read :
    Measurable (fun p : Parisi.Spatial.Env d L × Label d L =>
      Parisi.Cascade.pathMarks p.2.1 p.1.2.2) := by
  refine measurable_from_prod_countable_left fun q => ?_
  have hm : Measurable fun x : Parisi.Spatial.Env d L => x.2.2 :=
    measurable_snd.comp measurable_snd
  exact (measurable_pathMarks_fixed q.1).comp hm

private lemma measurable_readData :
    Measurable (Function.uncurry (readData (d := d) (L := L))) := by
  show Measurable fun p : Parisi.Spatial.Env d L × Label d L => readData p.1 p.2
  have h1 : Measurable fun p : Parisi.Spatial.Env d L × Label d L => p.1.1 :=
    measurable_fst.comp measurable_fst
  have h3 : Measurable fun p : Parisi.Spatial.Env d L × Label d L => p.2.2 :=
    measurable_snd.comp measurable_snd
  exact h1.prodMk (measurable_marks_read.prodMk h3)

private lemma measurable_profileEnergy_fixed (p : Parameters)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Measurable (fun z : Parisi.Noise (Parisi.Torus d L) =>
      Parisi.profileEnergy p (Parisi.torusK d L) z σ) := by
  unfold Parisi.profileEnergy Parisi.amplitudeEnergy
  exact Finset.measurable_sum _ fun f _ =>
    (measurable_const.mul (measurable_pi_apply f)).mul measurable_const

private lemma measurable_baseEnergy (p : Parameters) :
    Measurable (Function.uncurry (baseEnergy (d := d) (L := L) p)) := by
  show Measurable fun x : Parisi.Spatial.Env d L × Label d L =>
    Parisi.profileEnergy p (Parisi.torusK d L) x.1.1 x.2.2
  refine measurable_from_prod_countable_left fun q => ?_
  have h : Measurable fun x : Parisi.Spatial.Env d L => x.1 := measurable_fst
  exact (measurable_profileEnergy_fixed p q.2).comp h

private lemma measurable_pathAt_coord (k : ℕ) (a : Parisi.Torus d L) :
    Measurable fun z : Parisi.Spatial.Path d L => Parisi.Spatial.pathAt z k a := by
  simp only [Parisi.Spatial.pathAt]
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
  by_cases h : i.val < k
  · simp only [h, ↓reduceIte]
    exact (measurable_pi_apply a).comp (measurable_pi_apply i)
  · simp only [h, ↓reduceIte]
    exact measurable_const

private lemma measurable_terminal : Measurable (terminal d L) := by
  show Measurable fun x : Data d L =>
    Parisi.Spatial.twist (fun _ => 1) (Parisi.Spatial.pathAt x.2.1 (Parisi.Spatial.depth d)) x.2.2
  simp only [Parisi.Spatial.twist]
  refine Finset.measurable_sum _ fun a _ => ?_
  have hz : Measurable fun x : Data d L => Parisi.Spatial.pathAt x.2.1 (Parisi.Spatial.depth d) a :=
    (measurable_pathAt_coord (Parisi.Spatial.depth d) a).comp (measurable_fst.comp measurable_snd)
  have hs : Measurable fun x : Data d L => Parisi.sign (x.2.2 a) :=
    (measurable_of_countable Parisi.sign).comp
      ((measurable_pi_apply a).comp (measurable_snd.comp measurable_snd))
  exact (measurable_const.mul hz).mul hs

public theorem StIpRead : Parisi.StIpReadStatement := by
  unfold Parisi.StIpReadStatement
  intro p d L
  exact ⟨measurable_readData, measurable_baseEnergy p, measurable_terminal⟩

end Parisi.SingleTransfer.Proofs
