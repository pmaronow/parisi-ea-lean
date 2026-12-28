module
public import Parisi.Branch.Statements.Flip

namespace Parisi.Branch.Proofs

private theorem sign_spinProduct {V : Type} (f s : Parisi.Spin V) (x : V) :
    Parisi.sign (Parisi.Local.spinProduct f s x) = Parisi.sign (f x) * Parisi.sign (s x) := by
  unfold Parisi.Local.spinProduct
  cases f x <;> cases s x <;> simp [Parisi.sign]

private theorem sign_mul_self (b : Bool) : Parisi.sign b * Parisi.sign b = 1 := by
  cases b <;> simp [Parisi.sign]

private theorem weighted_flip {V : Type} [Fintype V] (w : V → ℝ) (f : Parisi.Spin V)
    (σ σ' : ℕ → Parisi.Spin V) (a b : ℕ)
    (ha : σ' a = Parisi.Local.spinProduct f (σ a))
    (hb : σ' b = Parisi.Local.spinProduct f (σ b)) :
    Parisi.weighted w σ' a b = Parisi.weighted w σ a b := by
  unfold Parisi.weighted Parisi.u
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ha, hb]
  simp only [sign_spinProduct]
  linear_combination (w x * Parisi.sign (σ a x) * Parisi.sign (σ b x)) * sign_mul_self (f x)

private theorem readOff_congr {n : ℕ} (F : Parisi.Local.Test n) (R R' : ℕ → ℕ → ℝ)
    (h : ∀ a b, a < n → b < n → R a b = R' a b) :
    Parisi.Local.readOff F R = Parisi.Local.readOff F R' := by
  unfold Parisi.Local.readOff
  congr 1
  funext i
  exact h _ _ i.val.1.isLt i.val.2.isLt

private theorem field_flip {V : Type} [Fintype V] [DecidableEq V] (p : Parisi.Parameters)
    (K : Parisi.Profile V) (i : V) (z : Parisi.Noise V) (f s s' : Parisi.Spin V)
    (hfi : f i = false) (hfj : ∀ j, j ≠ i → f j = true)
    (hs : ∀ j, j ≠ i → s' j = s j) :
    Parisi.Local.fieldAtSite p K i (Parisi.Local.gaugeNoise f z) s'
      = -Parisi.Local.fieldAtSite p K i z s := by
  unfold Parisi.Local.fieldAtSite
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j ≠ i
  · simp [Parisi.Local.gaugeNoise, Parisi.feature, Parisi.edgeSign, Parisi.sign, h,
      hfi, hfj j h, hs j h]
    split_ifs <;> ring
  · simp [h]

public theorem BranchFlipTest : Parisi.BranchFlipTestStatement := by
  unfold Parisi.BranchFlipTestStatement
  intro n x _hagr hsign hH
  unfold Parisi.Branch.Site.flipped
  intro k z u
  have hn : 0 < n := by
    have := x.d.hn
    omega
  have hcov : ∀ a, a < n → Parisi.Branch.pad (x.changeTuple u) a =
      Parisi.Local.spinProduct x.flip (Parisi.Branch.pad u a) := by
    intro a ha
    simp only [Parisi.Branch.pad, ha, ↓reduceDIte, Parisi.Branch.Site.changeTuple,
      Parisi.Branch.Site.changeSpin]
  have h0 : Parisi.Branch.pad (x.changeTuple u) 0 x.i = !(Parisi.Branch.pad u 0 x.i) := by
    rw [hcov 0 hn]
    exact (hsign (Parisi.Branch.pad u 0)).2
  have hflip_i : x.flip x.i = false := by
    simp [Parisi.Branch.Site.flip]
  have hflip_j : ∀ j, j ≠ x.i → x.flip j = true := fun j hj => by
    simp [Parisi.Branch.Site.flip, hj]
  have hsame : ∀ j, j ≠ x.i →
      Parisi.Branch.pad (x.changeTuple u) 0 j = Parisi.Branch.pad u 0 j := by
    intro j hj
    rw [hcov 0 hn]
    show decide (x.flip j = Parisi.Branch.pad u 0 j) = Parisi.Branch.pad u 0 j
    rw [hflip_j j hj]
    generalize Parisi.Branch.pad u 0 j = b
    cases b <;> rfl
  have hfield : Parisi.Local.fieldAtSite x.d.p x.D.K x.i (x.turn z)
      (Parisi.Branch.pad (x.changeTuple u) 0)
      = -Parisi.Local.fieldAtSite x.d.p x.D.K x.i z (Parisi.Branch.pad u 0) :=
    field_flip x.d.p x.D.K x.i z x.flip (Parisi.Branch.pad u 0)
      (Parisi.Branch.pad (x.changeTuple u) 0) hflip_i hflip_j hsame
  have hR : Parisi.Local.readOff x.d.F
      (Parisi.weighted (x.D.K x.i) (Parisi.Branch.pad (x.changeTuple u)))
      = Parisi.Local.readOff x.d.F (Parisi.weighted (x.D.K x.i) (Parisi.Branch.pad u)) :=
    readOff_congr x.d.F _ _ (fun a b ha hb =>
      weighted_flip (x.D.K x.i) x.flip _ _ a b (hcov a ha) (hcov b hb))
  have key : Parisi.Branch.pad u 0 x.i = false →
      x.test k z (Parisi.Branch.pad u)
        = x.test k (x.turn z) (Parisi.Branch.pad (x.changeTuple u)) := by
    intro hb
    have hi0 : Parisi.Branch.pad (x.changeTuple u) 0 x.i = true := by
      simp [h0, hb]
    have hsn1 : Parisi.sign (Parisi.Branch.pad (x.changeTuple u) 0 x.i) = 1 := by
      rw [hi0]
      simp [Parisi.sign]
    have hsn0 : Parisi.sign (Parisi.Branch.pad u 0 x.i) = -1 := by
      rw [hb]
      simp [Parisi.sign]
    have hz : Real.sqrt x.d.p.γ * x.turn z (Sum.inl x.i)
        = -(Real.sqrt x.d.p.γ * z (Sum.inl x.i)) :=
      (hH z).1
    have e1 : Real.sqrt x.d.p.γ * x.turn z (Sum.inl x.i)
        * Parisi.sign (Parisi.Branch.pad (x.changeTuple u) 0 x.i)
        = Real.sqrt x.d.p.γ * z (Sum.inl x.i) * Parisi.sign (Parisi.Branch.pad u 0 x.i) := by
      rw [hsn1, hsn0]
      linear_combination hz
    have e2 : Parisi.sign (Parisi.Branch.pad (x.changeTuple u) 0 x.i) *
        Parisi.Local.fieldAtSite x.d.p x.D.K x.i (x.turn z) (Parisi.Branch.pad (x.changeTuple u) 0)
        = Parisi.sign (Parisi.Branch.pad u 0 x.i) *
          Parisi.Local.fieldAtSite x.d.p x.D.K x.i z (Parisi.Branch.pad u 0) := by
      rw [hsn1, hsn0, hfield]
      ring
    unfold Parisi.Branch.Site.test Parisi.Local.factorTerm
    rw [hR, e1, e2]
  unfold Parisi.Branch.Site.posPart
  rw [h0]
  cases hb : Parisi.Branch.pad u 0 x.i
  · simp [key hb]
  · simp

end Parisi.Branch.Proofs
