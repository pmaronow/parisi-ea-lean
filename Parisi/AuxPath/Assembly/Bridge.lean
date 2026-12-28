module
public import Parisi.AuxPath.Statements.Bridge
public import Parisi.Packages.Interface

public section
namespace Parisi
open Spatial AuxPath Contracts

theorem auxPathPackage_of_steps
    (smooth : auxPathRegularityStatement) (transport : auxPathTransportStatement)
    (walk : auxPathWalkStatement) (avg : auxPathAverageStatement)
    (sample : auxPathSamplingStatement) (proj : auxPathProjConclusionStatement)
    (mom : auxPathMomentsStatement) (levelsStep : auxPathLevelsStatement)
    (tower : auxPathTowerStatement) (resp : auxPathResponseStatement)
    (collect : auxPathAggregateStatement) : AuxPathPackageStatement := by
  intro hk hc hg hgauge hbl hspec hr hgeo p
  obtain ⟨hlog, hder⟩ := transport hg hk (fun d L => (smooth hg p d L).2.2)
  refine hspec.mono ?_
  intro d hd L
  have hp := hd L
  obtain ⟨hpot, hreg, ha⟩ := smooth hg p d L
  have h1 := hpot 1 ⟨zero_le_one, le_rfl⟩
  have hs := mom d L ha
  obtain ⟨hi, hb⟩ := levelsStep p d L hs hp hreg
  obtain ⟨hjump, htrace⟩ := collect avg tower resp hk hr hlog p d L ha hs hp hi
    (fun σ => (h1 σ).2.2)
  exact ⟨fun s h => ⟨sample hk hc hg hder walk avg p d L ha s h, hpot s h⟩,
    fun k h z => ⟨hreg k h z, (hb k h z).1, (hb k h z).2.1⟩, hjump,
    proj hg hgauge hbl hgeo p d L hp h1 (avg p d L ha 1).1,
    fun k h z => (hb k h z).2.2, htrace⟩

end Parisi
