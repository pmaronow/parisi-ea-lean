module
public import Parisi.GlobalJensen.Statements.Pointwise
public import Parisi.GlobalJensen.Statements.Integration
import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

theorem globalJensenIntegrable_of_windowTest_replicaBounded
    (hw : globalJensenWindowTestStatement) (hb : globalJensenReplicaBoundedStatement) :
    globalJensenIntegrableStatement := by
  intro hr V _ P A i j q
  have ht := hw V A (hr.2.2.2.1 V A).1 i j q
  have hi := hb (Spin V) (hr.1 (Spin V)).1 P _ 4 (by positivity) ht.1 ht.2
  exact ⟨hi.1, hi.2.2⟩

theorem globalJensenAverage_of_pointwise_integrable_integralMean
    (hs : globalJensenPointwiseStatement) (hi : globalJensenIntegrableStatement)
    (hm : globalJensenIntegralMeanStatement) : globalJensenAverageStatement := by
  intro hr d L i j q P he
  let F := fun (A : Window (Torus d L)) (σ : ℕ → Spin (Torus d L)) =>
    ((window A σ i j).val - q.val) ^ 2
  let I := fun (A : Window (Torus d L)) (G : Law (Spin (Torus d L))) =>
    ∫ σ, F A σ ∂(replicas G).toMeasure
  have hI := fun A => hi hr (Torus d L) P A i j q
  refine hm (Torus d L) _ P (I (whole d L)) (fun x => I (neighbors x))
    (hI (whole d L)).2 (fun x => (hI (neighbors x)).2) ?_
  intro G
  exact hm (Torus d L) _ (replicas G) (F (whole d L)) (fun x => F (neighbors x))
    ((hI (whole d L)).1 G) (fun x => (hI (neighbors x)).1 G) (hs d L i j q he)

theorem globalJensenMeanBound : globalJensenMeanBoundStatement := by
  intro V _ _ r b h
  unfold mean
  rw [← Fintype.expect_eq_sum_div_card]
  exact Finset.expect_le Finset.univ_nonempty fun x _ => h x

end Parisi
