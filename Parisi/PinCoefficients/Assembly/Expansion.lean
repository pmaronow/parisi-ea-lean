module
public import Parisi.PinCoefficients.Statements.Expansion

public section
noncomputable section
open scoped Classical
namespace Parisi
open Spatial PC

theorem PCExpQuotient_of_fibers
    (hs : PCExpShiftStatement) (hg : PCExpFiberStatement)
    (hn : PCExpNormStatement) (hr : PCExpRatioStatement) :
    PCExpQuotientStatement := by
  intro p d L B i e y hy F hF
  obtain ⟨r,hrpos,hw⟩ := hs p d L B i e y hy
  have hz := (hn p d L B i e).1
  exact hr p d L B i e (move (scaleAt p B y) e) (expPoint p B e y)
    (r * expZ p i B e) (mul_pos hrpos hz)
    (hg p d L B i e (expPoint p B e y) r _ hz hw) F hF

theorem PCExpIdentity_of_geometric
    (hq : PCExpQuotientStatement) (hn : PCExpNormStatement)
    (hd : PCExpDegreeStatement) (hp : PCExpProductStatement)
    (hg : PCExpGeometricStatement) (hs : PCExpStableStatement)
    (hc : PCExpCollectStatement) (he : PCExpEvaluateStatement) :
    PCExpIdentityStatement := by
  intro p d L B i F hF e y hy q
  let n := numerator p i B F e
  let c := numerator p i B (fun _ => 1) e
  let f := value p i B F (move (scaleAt p B y) e)
  let s := expPoint p B e y
  let C := fun β => coeff p i B F β e
  obtain ⟨hf,hquot⟩ := hq p d L B i e y hy F hF
  have hgeom := hg d L B q n c s f (hn p d L B i e).2.1 hquot (hp d L B s)
  have hcollect := hc d L B q n c s C
    (hs p d L B (fun j A D => (hd d L B j A D).1) i F e q)
  have hsum : (∑ β ∈ box B q, mono β s * C β) =
      ∑ β ∈ box B q, tau d ^ (∑ x, β x) * mono β y * mono β (field p B e) * C β := by
    exact Finset.sum_congr rfl (fun β _ => congrArg (· * C β) (he p d L B e y β).1)
  refine ⟨hf, sub_eq_iff_eq_add.mpr (hgeom.trans ?_)⟩
  rw [hcollect, hsum, add_assoc, add_comm]

theorem PCExpCoefficient_of_stability
    (hn : PCExpNormStatement) (hd : PCExpDegreeStatement) (hs : PCExpStableStatement)
    (hm : PCExpMaxStatement) (ha : PCExpAmplitudeStatement)
    (hc : PCExpCardinalStatement) (hb : PCExpBoundStatement) :
    PCExpCoefficientStatement := by
  intro p d L B i F hF β e
  let q := ∑ x, β x
  let n := numerator p i B F e
  let c := numerator p i B (fun _ => 1) e
  have hnorm := hn p d L B i e
  have hc0 : c ∅ = 1 := hnorm.2.1
  have hmax := hm d L B (fun A => |c A|) (by rw [hc0, abs_one]) (fun _ => abs_nonneg _) q
  obtain ⟨hpos, hamp⟩ := ha p d L B i e q hmax
  let U := fun (j : ℕ) (A : Finset (Torus d L)) (D : ExpList B j) =>
    if expIdx B A D = β then expWeight B (n A) c D else 0
  have hu : ∀ j, j ≤ q → ∀ A, A ⊆ B → ∀ D, |U j A D| ≤ capN p i B (q+1) e := by
    intro j hj A hA D
    unfold U
    split
    · exact hamp j A hA (Or.inl hj) D (n A) (hnorm.2.2 F hF A)
    · exact abs_zero.trans_le hpos
  have hsum := hb d L B q (hc d L B q) U (fun _ => 0) _ hpos hu
    (fun _ => abs_zero.trans_le hpos)
  rw [hs p d L B (fun j A D => (hd d L B j A D).1) i F e q β le_rfl]
  rw [Finset.sum_const_zero, add_zero] at hsum
  exact hsum

theorem PCExpRemainder_of_terms
    (hn : PCExpNormStatement) (hd : PCExpDegreeStatement)
    (hp : PCExpProductStatement) (he : PCExpEvaluateStatement)
    (hm : PCExpMaxStatement) (ha : PCExpAmplitudeStatement) (hg : PCExpScalingStatement)
    (hc : PCExpCardinalStatement) (hb : PCExpBoundStatement) :
    PCExpRemainderStatement := by
  intro p d L B i F hF e q y hy ht f hf
  let n := numerator p i B F e
  let c := numerator p i B (fun _ => 1) e
  let s := expPoint p B e y
  have hnorm := hn p d L B i e
  have hc0 : c ∅ = 1 := hnorm.2.1
  have hmax := hm d L B (fun A => |c A|) (by rw [hc0, abs_one]) (fun _ => abs_nonneg _) q
  obtain ⟨hN, hamp⟩ := ha p d L B i e q hmax
  have hnonneg : ∀ A, 0 ≤ expPart B (field p B e) A := by
    intro A
    rw [expPart]
    apply Finset.prod_nonneg
    intro x _
    split
    · exact (Real.exp_pos _).le
    · exact zero_le_one
  have hfields := hm d L B (expPart B (field p B e)) (by simp [expPart]) hnonneg q
  obtain ⟨hH, hscale⟩ := hg p d L B e q y ht (fun β => (he p d L B e y β).2 hy)
    (hp d L B (field p B e)) hfields
  let M := capN p i B (q+1) e * (expScale d B.card q * capH p B (q+1) e)
  have hM : 0 ≤ M := mul_nonneg hN hH
  have hterm : ∀ j A, A ⊆ B → expSlots q j A → ∀ (D : ExpList B j) (v : ℝ),
      |v| ≤ c A → q < ∑ x, expIdx B A D x → |expTerm B s v c A D| ≤ M := by
    intro j A hA hj D v hv hdeg
    rw [expTerm, abs_mul]
    exact mul_le_mul (hamp j A hA hj D v hv) (hscale j A hA hj D hdeg)
      (abs_nonneg _) hN
  let U := fun (j : ℕ) (A : Finset (Torus d L)) (D : ExpList B j) =>
    if q < ∑ x, expIdx B A D x then expTerm B s (n A) c A D else 0
  let V := fun D : ExpList B (q+1) => expTerm B s f c ∅ D
  refine hb d L B q (hc d L B q) U V M hM ?_ ?_
  · intro j hj A hA D
    unfold U
    split
    · rename_i hdeg
      exact hterm j A hA (Or.inl hj) D (n A) (hnorm.2.2 F hF A) hdeg
    · exact abs_zero.trans_le hM
  · intro D
    exact hterm (q+1) ∅ (Finset.empty_subset B) (Or.inr ⟨rfl,rfl⟩) D f
      (hf.trans_eq hc0.symm) (hd d L B (q+1) ∅ D).1

theorem PCExpansion_of_estimates
    (hc : PCExpCoefficientStatement) (hi : PCExpIdentityStatement)
    (hr : PCExpRemainderStatement) : PCExpansionStatement := by
  intro p d L B i F hF
  refine ⟨hc p d L B i F hF, ?_⟩
  intro q _ y hy ht e
  have hypos : ∀ x, 0 < y x := fun x => zero_lt_one.trans_le (hy x).1
  obtain ⟨hf, hidentity⟩ := hi p d L B i F hF e y hypos q
  rw [hidentity]
  refine (hr p d L B i F hF e q y hy ht _ hf).trans_eq ?_
  by_cases hempty : B.card = 0
  · simp only [expScale, ite_eq_left hempty, zero_mul, mul_zero]
  · simp only [expScale, ite_eq_right hempty]
    ac_rfl

theorem PCExpansion_of_leaves
    (hs : PCExpShiftStatement) (hf : PCExpFiberStatement)
    (hn : PCExpNormStatement) (hr : PCExpRatioStatement)
    (hd : PCExpDegreeStatement) (hp : PCExpProductStatement)
    (hg : PCExpGeometricStatement) (hst : PCExpStableStatement)
    (hcol : PCExpCollectStatement) (he : PCExpEvaluateStatement)
    (hm : PCExpMaxStatement) (ha : PCExpAmplitudeStatement)
    (hsc : PCExpScalingStatement) (hc : PCExpCardinalStatement)
    (hb : PCExpBoundStatement) : PCExpansionStatement :=
  PCExpansion_of_estimates
    (PCExpCoefficient_of_stability hn hd hst hm ha hc hb)
    (PCExpIdentity_of_geometric (PCExpQuotient_of_fibers hs hf hn hr) hn hd hp hg hst hcol he)
    (PCExpRemainder_of_terms hn hd hp he hm ha hsc hc hb)

end Parisi
