module
public import Parisi.PinLikelihood.Statements.Change
public import Parisi.PinLikelihood.Assembly.Scalar
import Mathlib.MeasureTheory.Integral.Pi

public section
open MeasureTheory
namespace Parisi
open Spatial

theorem plAffineIntegrable_of_scalar : plAffineIntegrableStatement := by
  intro scalar iidEq V _ a b ha
  have : IsProbabilityMeasure standard := by unfold standard; infer_instance
  rw [iidEq V]
  exact Integrable.fintype_prod (f := fun y => plAffine (a y) (b y))
    (fun y => (scalar _ _ (ha y)).1)

theorem plSplit_of_iid : plSplitStatement := by
  intro iidEq V E _ _
  have : IsProbabilityMeasure standard := by unfold standard; infer_instance
  rw [iidEq V, iidEq E, iidEq (V ⊕ E)]
  exact measurePreserving_sumPiEquivProdPi_symm (X := fun _ : V ⊕ E => ℝ)
    (fun _ => standard)

theorem plAffineTest_of_boxes (scalar : plAffineScalarStatement)
    (mass : plMassStatement) (box : plBoxStatement) (piLaw : plAffinePiStatement)
    (transport : plTransportStatement) : plAffineTestStatement := by
  intro V _ a b ha H hm hb
  have law := piLaw mass box plAffineIntegrable_of_scalar scalar plIid V a b ha
  have hu : Measurable (plAffineProd a b) := by
    unfold plAffineProd plAffine
    fun_prop
  have hn (h : V → ℝ) : 0 ≤ plAffineProd a b h :=
    Finset.prod_nonneg fun y _ => mul_nonneg (ha y).le (Real.exp_pos _).le
  have hi : Integrable H (iid V).toMeasure :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun h => by simpa only [Real.norm_eq_abs] using hb h)
  exact (transport _ _ _ _ hu hn law H hm hi).2

theorem plChanged_of_sections (aff : plAffineTestStatement) (glue : plGlueStatement)
    (mapTest : plMapTestStatement) (mass : plMassStatement) (reg : plRegularStatement)
    (norm : plNormStatement) (fixed : plFixedEdgeStatement) (prod : plSiteProductStatement)
    (shift : plShiftEvalStatement) (st : plStandardizeStatement)
    (nn : plVarianceNonnegStatement) (sc : plScalesStatement) : plChangedStatement := by
  intro p d L B
  obtain ⟨ha, hu, hpos⟩ := reg p d L B
  have hi := (norm p d L B).1
  refine mapTest mass _ _ _ _ ha hpos hi ?_
  intro H hm hb
  refine glue plSplit_of_iid plIid (Torus d L) (Edge (Torus d L)) _ _ hu hi ha H hm hb ?_
  intro e
  obtain ⟨a, b, h, he⟩ := fixed prod shift st nn sc p d L B e
  have hme : Measurable (fun h : Torus d L → ℝ => Sum.elim h e) := by
    apply measurable_pi_iff.mpr
    rintro (y|j)
    · exact measurable_pi_apply y
    · exact measurable_const
  have ht := aff _ a b h (fun x => H (Sum.elim x e)) (hm.comp hme)
    (fun _ => hb _)
  simp_rw [fun x => (he x).1, fun x => (he x).2]
  exact ht

end Parisi
