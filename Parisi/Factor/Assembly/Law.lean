module
public import Parisi.Factor.Statements.Law

@[expose] public section
namespace Parisi
open Local

theorem faLaw_of_gauge (mass : faMassStatement) (meas : faRealizedMeasStatement)
    (kernel : faKernelStatement) (mx : faXMeasStatement) (first : faFirstSpinStatement)
    (test : faBoundedTestStatement) (indicators : faIndicatorsStatement) : faLawStatement := by
  intro gauge rep V _ _ p K
  have hm := mass V p K
  obtain ⟨Q, hQ, hfst⟩ := kernel V p K (meas V p K hm) (rep.1 (Spin V)).1
  have hg := gauge V (amplitudes p K)
  obtain ⟨P, hP, hstrong⟩ := hg.2.2.1
  refine ⟨Q, P, hQ, hfst, indicators _ _ Q P faX (mx V) ?_, hstrong⟩
  intro f hf hb
  rw [hP]
  exact (test V p K Q f hQ (mx V) hf hb
    (fun z => (first V p K z (fun τ => f (gaugeNoise τ z)) (hm z)).2)).trans
      (hg.2.2.2.1 f hf hb)

end Parisi
