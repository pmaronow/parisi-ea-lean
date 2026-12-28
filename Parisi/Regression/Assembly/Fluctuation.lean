module
public import Parisi.Regression.Statements.Fluctuation

public section
open MeasureTheory
namespace Parisi
open Local

theorem RegGauge_of_image (samples : RegSampleSiteStatement) (one : RegOneStatement)
    (boltz : RegBoltzmannStatement) (image : RegGaugeImageStatement) : RegGaugeStatement := by
  intro rep gauge p C s
  have h := gauge s.U (regShift p s)
  obtain ⟨P,he,hP⟩ := h.2.2.1
  refine ⟨P, hP, image s.U (regShift p s) ((samples rep p C s).2 _) (one s.U)
    ((boltz s.U).2 _) P ?_⟩
  intro f hf hb
  rw [he]
  exact h.2.2.2.1 f hf hb

theorem RegLinearVariance_of_lip (linear : RegLinearLipStatement)
    (sq : RegCentralSquareStatement) : RegLinearVarianceStatement := by
  intro bl I _ _ P u hp
  have h := linear I u
  have b := (bl I P 1 zero_lt_one hp).2 _ _ (Real.sqrt_nonneg _) h.2
  have hsq := sq _ P _ h.1 b.1
  refine ⟨h.1, hsq.1, hsq.2.1, ?_⟩
  have nn : 0 ≤ sqNorm u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsq.2.2]
  simpa only [one_mul, Real.sq_sqrt nn] using b.2

theorem RegFluctuation_of_gauge (gauge : RegGaugeStatement) (bl : RegLinearVarianceStatement)
    (rows : RegSecondMomentsStatement) (pull : RegPullSquareStatement) :
    RegFluctuationStatement := by
  intro rep g b p C s
  obtain ⟨P, hp, he⟩ := gauge rep g p C s
  obtain ⟨hm,hi,hs,hv⟩ := bl b _ P (regSlope p s) hp
  exact pull p C s P he hm hi hs (hv.trans (rows p C s).2.1)

end Parisi
