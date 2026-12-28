module
public import Parisi.NearFull.Statements.Finish

@[expose] public section
open Filter Topology
namespace Parisi
open Local Contracts

theorem nfRegular_of_stats (control : nfControlStatement) (stats : nfStatsStatement) :
    nfRegularStatement := by
  intro p C D α s hD sel
  obtain ⟨hall, _, hf, _, ht, hd⟩ := sel
  have hc := fun n => control (D n).V (D n).K C (α n) (s n)
    (D n).valid (hD.1 n) (hall n).1
  have hs := fun n => stats (D n).V (D n).K (α n) (s n) (hall n).2
  refine ⟨fun n => (hc n).2.1, fun n => (hc n).2.2.2, hD.2.1, ?_, ?_⟩
  · have hm := (hf.mul hd).add (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hf)
    rw [mul_zero, sub_self, add_zero] at hm
    exact hm.congr' (Eventually.of_forall fun n => (hs n).2.2.symm)
  · have hm := hf.mul ht
    rw [mul_zero] at hm
    exact hm.congr' (Eventually.of_forall fun n => (hs n).2.1.symm)

theorem nfRestoredLimit_of_increment (inc : nfIncrementStatement) : nfRestoredLimitStatement := by
  intro prof spin p C D α s hD sel
  obtain ⟨hall, _, hf, hi, _, _⟩ := sel
  have hm := (hf.mul hi).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hf).mul_const (nfSingle p))
  rw [one_mul, sub_self, zero_mul, add_zero] at hm
  exact hm.congr' (Eventually.of_forall fun n =>
    (inc prof spin p _ _ C (α n) (s n) (D n).valid (hD.1 n) (hall n).1 (hall n).2).symm)

theorem nfRestore_of_regular (reg : nfRegularStatement) (close : nfCloseStatement)
    (limit : nfRestoredLimitStatement) : nfRestoreStatement := by
  intro prof spin p C D α s hD sel
  obtain ⟨h, hr⟩ := reg p C D α s hD sel
  have hc := close p C D α s hD (fun n => one_half_pos.trans (sel.1 n).1.1) sel.2.1 sel.2.2.1
  exact ⟨h, nfRadius C, rfl, hr, hc, limit prof spin p C D α s hD sel⟩

theorem nfNearFull_of_selection (selection : nfSelectionStatement) (restore : nfRestoreStatement)
    (rid : RetentionIdentityStatement) (ret : RetentionStatement)
    (prof : ProfileStatement) (spin : SpinKernelStatement) : NearFullStatement := by
  intro p C D hD
  obtain ⟨α, s, hs⟩ := selection rid ret p C D hD
  have hr := restore prof spin p C D α s hD hs
  obtain ⟨hall, ha, hf, hi, ht, hd⟩ := hs
  exact ⟨α, s, hall, ha, hf, hi, ht, hd, hr⟩

end Parisi
