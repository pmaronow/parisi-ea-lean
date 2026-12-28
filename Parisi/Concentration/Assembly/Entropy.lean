module
public import Parisi.Concentration.Statements.Entropy

@[expose] public section
namespace Parisi

theorem concEntropy_of_energy (hs : ConcSlopeStatement) (hg : ConcGradientStatement)
    (hb : ConcTiltBoundsStatement) (hc : ConcHalfChainStatement)
    (he : ConcEnergyStatement) (hlsi : ConcLSIStatement) : ConcEntropyStatement := by
  intro n Q V hV Z L _ hlip hZ hB a _
  have hd := hZ.differentiable (by simp)
  have hgrad := hg n Z L (hs n Z L hlip hd)
  obtain ⟨hfull, _, hi, hilog⟩ := hb n Q Z hZ.continuous hB a
  obtain ⟨hhalf, hpos, _⟩ := hb n Q Z hZ.continuous hB (a / 2)
  obtain ⟨hdg, hsquare, hchain⟩ := hc n Z hd a
  obtain ⟨hK, henergy, hle⟩ := he n Q Z L a hgrad hfull hi hchain
  have hent := hlsi n Q V hV _ hdg hhalf hK hpos henergy
  rw [hsquare] at hent
  exact ⟨hi, hilog, hent.trans hle⟩

theorem concSmoothMGF_of_entropy (he : ConcEntropyStatement) (hb : ConcTiltBoundsStatement)
    (hh : ConcHerbstStatement) : ConcSmoothMGFStatement := by
  intro n Q V hV Z L hL hlip hZ hB
  exact hh n Q Z L hZ.continuous hB
    (fun b => (hb n Q Z hZ.continuous hB b).2.2.1)
    (fun a ha => (he n Q V hV Z L hL hlip hZ hB a ha).2.2)

theorem concSmoothMGF_of_leaves (hs : ConcSlopeStatement) (hg : ConcGradientStatement)
    (hb : ConcTiltBoundsStatement) (hc : ConcHalfChainStatement)
    (he : ConcEnergyStatement) (hlsi : ConcLSIStatement) (hh : ConcHerbstStatement) :
    ConcSmoothMGFStatement :=
  concSmoothMGF_of_entropy (concEntropy_of_energy hs hg hb hc he hlsi) hb hh

end Parisi
