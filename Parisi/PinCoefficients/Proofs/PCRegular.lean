module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

public theorem PCRegular : Parisi.PCRegularStatement := by
  unfold Parisi.PCRegularStatement
  intro p d L B W hpos hg hnum i F
  have hg' := hg
  unfold Parisi.PC.regular at hg'
  obtain ⟨hgM, hgI⟩ := hg'

  have hgI' : ∀ (β : B → ℕ) (e : Parisi.Spatial.Env d L),
      Parisi.Spatial.likelihood p B (Parisi.PC.move (Parisi.PC.pinVec p B β) e).1 *
          W (Parisi.PC.move (Parisi.PC.pinVec p B β) e).1 =
        Parisi.Spatial.likelihood p B e.1 * W e.1 :=
    fun β e => hgI β e

  have hNM : ∀ (G : Parisi.Spin (Parisi.Torus d L) → ℝ) (A : Finset (Parisi.Torus d L)),
      Measurable (fun e : Parisi.Spatial.Env d L => Parisi.Spatial.numerator p i B G e A) := by
    intro G A
    have h := hnum i G A
    unfold Parisi.PC.regular at h
    exact h.1
  have hNI : ∀ (G : Parisi.Spin (Parisi.Torus d L) → ℝ) (A : Finset (Parisi.Torus d L))
      (β : B → ℕ) (e : Parisi.Spatial.Env d L),
      Parisi.Spatial.numerator p i B G (Parisi.PC.move (Parisi.PC.pinVec p B β) e) A =
        Parisi.Spatial.numerator p i B G e A := by
    intro G A β e
    have h := hnum i G A
    unfold Parisi.PC.regular at h
    exact h.2 β e

  have hmaj : ∀ (k : ℕ) (e : Parisi.Spatial.Env d L),
      Parisi.PC.major p i B W k e =
        |Parisi.Spatial.likelihood p B e.1 * W e.1| * Parisi.PC.capN p i B k e := by
    intro k e
    unfold Parisi.PC.major
    rw [abs_mul, abs_of_pos (hpos e.1)]

  have hcapM : ∀ k : ℕ,
      Measurable (fun e : Parisi.Spatial.Env d L => Parisi.PC.capN p i B k e) := by
    intro k
    unfold Parisi.PC.capN
    exact Finset.measurable_sum _ (fun A _ =>
      (continuous_abs.measurable.comp (hNM (fun _ => 1) A)).pow_const k)
  have hcapI : ∀ (k : ℕ) (β : B → ℕ) (e : Parisi.Spatial.Env d L),
      Parisi.PC.capN p i B k (Parisi.PC.move (Parisi.PC.pinVec p B β) e) =
        Parisi.PC.capN p i B k e := by
    intro k β e
    unfold Parisi.PC.capN
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [hNI (fun _ => 1) A β e]

  have hmajM : ∀ k : ℕ,
      Measurable (fun e : Parisi.Spatial.Env d L => Parisi.PC.major p i B W k e) := by
    intro k
    have hfun : (fun e : Parisi.Spatial.Env d L => Parisi.PC.major p i B W k e) =
        fun e => |Parisi.Spatial.likelihood p B e.1 * W e.1| * Parisi.PC.capN p i B k e :=
      funext (hmaj k)
    rw [hfun]
    exact (continuous_abs.measurable.comp hgM).mul (hcapM k)

  have hcoeffI : ∀ (G : Parisi.Spin (Parisi.Torus d L) → ℝ) (α β : B → ℕ)
      (e : Parisi.Spatial.Env d L),
      Parisi.Spatial.coeff p i B G α (Parisi.PC.move (Parisi.PC.pinVec p B β) e) =
        Parisi.Spatial.coeff p i B G α e := by
    intro G α β e
    unfold Parisi.Spatial.coeff
    simp only [hNI]
  have hcoeffM : ∀ (G : Parisi.Spin (Parisi.Torus d L) → ℝ) (α : B → ℕ),
      Measurable (fun e : Parisi.Spatial.Env d L => Parisi.Spatial.coeff p i B G α e) := by
    intro G α
    unfold Parisi.Spatial.coeff
    dsimp only
    refine Finset.measurable_sum _ (fun j _ =>
      Finset.measurable_sum _ (fun A _ => Finset.measurable_sum _ (fun D _ => ?_)))
    split_ifs
    · exact (measurable_const.mul (hNM G A)).mul
        (Finset.measurable_prod _ (fun l _ => hNM (fun _ => 1) (D l).val))
    · exact measurable_const
  have hwcM : ∀ β : B → ℕ,
      Measurable (fun e : Parisi.Spatial.Env d L => Parisi.PC.wc p i B F W β e) := by
    intro β
    unfold Parisi.PC.wc
    exact hgM.mul (hcoeffM F β)
  refine ⟨fun k => ?_, fun β => ?_⟩
  · unfold Parisi.PC.regular
    refine ⟨hmajM k, ?_⟩
    intro β' e
    rw [hmaj k (Parisi.PC.move (Parisi.PC.pinVec p B β') e), hmaj k e, hgI' β' e,
      hcapI k β' e]
  · unfold Parisi.PC.regular
    refine ⟨hwcM β, ?_⟩
    intro β' e
    unfold Parisi.PC.wc
    rw [hgI' β' e, hcoeffI F β β' e]

end Parisi.PinCoefficients.Proofs
