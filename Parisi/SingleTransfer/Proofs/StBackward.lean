module
public import Parisi.SingleTransfer.Statements.Symmetry

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.ST

private lemma partition_transfer {V : Type} [Fintype V] [DecidableEq V]
    (q : Spin V → Spin V) (hq : Function.Bijective q)
    (H H' T T0 : Spin V → ℝ)
    (hH : ∀ σ, H' (q σ) = H σ) (hT : ∀ σ, T (q σ) = T0 σ) :
    partition (fun σ => H' σ + T σ) = partition (fun σ => H σ + T0 σ) := by
  have key : ∑ σ, Real.exp (H' (q σ) + T (q σ)) = ∑ σ, Real.exp (H' σ + T σ) :=
    Equiv.sum_comp (Equiv.ofBijective q hq) (fun σ => Real.exp (H' σ + T σ))
  simp only [partition]
  rw [← key]
  exact Finset.sum_congr rfl fun σ _ => by rw [hH σ, hT σ]

private lemma signed_affine {d : Dim} {L : Side} {U : Vec d L → Vec d L}
    (hU : ST.Signed U) (x y : Vec d L) (c : ℝ) :
    (fun a => U x a + c * U y a) = U (fun a => x a + c * y a) := by
  obtain ⟨π, ε, -, hε⟩ := hU
  funext a
  simp only [hε]
  ring

private lemma integral_transfer {d : Dim} {L : Side} {U : Vec d L → Vec d L}
    (hU : ST.Signed U) (hP : ST.Preserves U) (m c : ℝ)
    {F F' : Vec d L → ℝ} (hF : ∀ z, F' (U z) = F z) (x : Vec d L) :
    ∫ y, Real.exp (m * F' (fun a => U x a + c * y a)) ∂(iid (Torus d L)).toMeasure =
      ∫ y, Real.exp (m * F (fun a => x a + c * y a)) ∂(iid (Torus d L)).toMeasure := by
  obtain ⟨hmp, hemb⟩ : MeasurePreserving U (iid (Torus d L)).toMeasure
      (iid (Torus d L)).toMeasure ∧ MeasurableEmbedding U := hP
  have hcov : ∫ y, Real.exp (m * F' (fun a => U x a + c * U y a)) ∂(iid (Torus d L)).toMeasure =
      ∫ y, Real.exp (m * F' (fun a => U x a + c * y a)) ∂(iid (Torus d L)).toMeasure :=
    hmp.integral_comp hemb (fun y => Real.exp (m * F' (fun a => U x a + c * y a)))
  have hkey : ∀ y : Vec d L, F' (fun a => U x a + c * U y a) = F (fun a => x a + c * y a) :=
    fun y => (congrArg F' (signed_affine hU x y c)).trans (hF _)
  rw [← hcov]
  congr 1
  funext y
  rw [hkey y]

private lemma backward_transfer {d : Dim} {L : Side} {H H' : Spin (Torus d L) → ℝ}
    {U : Vec d L → Vec d L} (hU : ST.Signed U) (hP : ST.Preserves U) (s : ℝ)
    (h0 : ∀ x, partition (fun σ => H' σ + Spatial.twist (fun _ => 1) (U x) σ) =
      partition (fun σ => H σ + Spatial.twist (fun _ => 1) x σ)) :
    ∀ j x, backward H' s j (U x) = backward H s j x := by
  intro j
  induction j with
  | zero =>
    intro x
    simp only [backward]
    exact congrArg Real.log (h0 x)
  | succ j ih =>
    intro x
    simp only [backward]
    congr 1
    congr 1
    exact integral_transfer hU hP _ _ ih x

public theorem StBackward : Parisi.StBackwardStatement := by
  unfold Parisi.StBackwardStatement
  intro p d L R U q hc hP w s
  obtain ⟨-, hUs, hq, hE, hT⟩ := hc
  have h0 : ∀ x, partition (fun σ => profileEnergy p (torusK d L) (R w) σ +
      Spatial.twist (fun _ => 1) (U x) σ) =
      partition (fun σ => profileEnergy p (torusK d L) w σ +
      Spatial.twist (fun _ => 1) x σ) :=
    fun x => partition_transfer q hq _ _ _ _ (fun σ => hE w σ) (fun σ => hT x σ)
  exact fun j x => backward_transfer hUs hP s h0 j x

end Parisi.SingleTransfer.Proofs
