module
public import Parisi.Regression.Statements.Sampling

public section
open MeasureTheory
namespace Parisi
open Local Contracts

theorem RegSampling_of_tagged (tag : RegTaggedStatement) (joint : RegIntegrationStatement) :
    RegSamplingStatement := by
  intro rep X V _ μ _ G hG
  have hm := (rep.1 (Spin V)).1.comp hG
  exact joint X V μ G hG hm (tag X X V G id hm measurable_id)

theorem RegSampleSite_of_sampling (sample : RegSamplingStatement)
    (boltz : RegBoltzmannStatement) (maps : RegKernelMapsStatement) : RegSampleSiteStatement := by
  intro rep p C s
  have m := maps p C s (boltz s.U).1
  exact ⟨sample rep _ _ _ _ m.2.1, fun a => sample rep _ _ _ _ (m.2.2.1 a)⟩

theorem RegTransport_of_images (rows : RegRowsStatement) (ind : RegIndependentStatement)
    (site : RegSampleSiteStatement) (boltz : RegBoltzmannStatement) (maps : RegKernelMapsStatement)
    (ham : RegHamiltonianStatement) (env : RegEnvironmentStatement) (tag : RegTaggedStatement)
    (orig : RegOriginalImageStatement) (fresh : RegFreshImageStatement) :
    RegTransportStatement := by
  intro rep shift p C s
  obtain ⟨h₁,h₂⟩ := site rep p C s
  have h₃ := h₂ (regShift p s)
  obtain ⟨hp,_,_,ho,hn,hs,hr⟩ := maps p C s (boltz s.U).1
  have ht := tag (RegEnv s.U) (s.U → ℝ) s.U (regPhysical p s) (fun y => y.2.2)
    ((rep.1 (Spin s.U)).1.comp hp) measurable_snd.snd
  have he := env s.U (ind _ _) (ind _ _) _ _ hs hr
    (shift s.U p.γ (regV p s) p.hγ (rows p C s).1).1
  refine ⟨h₁, h₃, ho, hn, ?_⟩
  rw [orig p C s h₁ ho hs ht (fun x => (ham p C s x).1),
      fresh p C s h₃ hn hr ht (fun x => (ham p C s x).2), he]

end Parisi
