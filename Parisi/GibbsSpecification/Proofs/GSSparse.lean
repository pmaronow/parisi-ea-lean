module
public import Parisi.GibbsSpecification.Statements.Projection

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory ProbabilityTheory Set
open scoped Classical
open Parisi

private theorem bond_marginal (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V]
    (e : Axis d → V) (b : SpinGlass.Bond V) :
    (SpinGlass.disorderLaw (gsK e) p.t p.γ).map (fun w : SpinGlass.Disorder V => w (.inl b)) =
      gsColumn p e (.inl b) := by
  unfold SpinGlass.disorderLaw gsColumn
  rw [Measure.infinitePi_map_eval]

private theorem bond_zero_ae (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V]
    (e : Axis d → V) (b : SpinGlass.Bond V)
    (hcol : gsColumn p e (.inl b) = Measure.dirac 0) :
    ∀ᵐ w ∂SpinGlass.disorderLaw (gsK e) p.t p.γ, w (.inl b) = 0 := by
  have hmap : ∀ᵐ y ∂(SpinGlass.disorderLaw (gsK e) p.t p.γ).map
      (fun w : SpinGlass.Disorder V => w (.inl b)), y = 0 := by
    rw [bond_marginal, hcol]
    exact (ae_dirac_iff (p := fun x : ℝ => x = 0) (measurableSet_singleton (0 : ℝ))).mpr rfl
  exact ae_of_ae_map (measurable_pi_apply _).aemeasurable hmap

public theorem GSSparse : Parisi.GSSparseStatement := by
  intro hd hv p d V _ _ e
  unfold gsSparse
  rw [ae_all_iff]
  intro b
  by_cases hb : b.val ∈ range (gsPair e)
  · exact ae_of_all _ (fun w h => absurd hb h)
  · have hcol : gsColumn p e (.inl b) = Measure.dirac 0 := by
      rw [hv hd p d V e b]
      simp [hb]
    exact (bond_zero_ae p d V e b hcol).mono (fun w hw _ => hw)

end Parisi.GibbsSpecification.Proofs
