module
public import Parisi.AuxLevel.Statements.Targets
public import Parisi.Packages.Interface

@[expose] public section
open Filter
namespace Parisi
open Spatial Contracts

theorem auxLevelPackage_of_estimates (hi : ALIsolationStatement) (hp : ALProjectionStatement)
    (hs : ALScaleStatement) (hg : ALSpatialStatement) : AuxLevelPackageStatement := by
  intro hpath hgauss hspec haux _hscales hgeom p
  filter_upwards [hpath p, hspec, hs] with d hd hsp hsc
  intro L
  have hu := haux p d L
  have hi' := hi hgauss.2.1 hgauss.1 p d L (hd L) hu (hsp L)
  obtain ⟨hn, hlim⟩ := hsc p L hu (hsp L)
  have hmass := (hp hgauss.2.1 p d L (hd L) hu (hsp L) hn hi').trans hlim
  have ht : alTranslation d L := ((hgeom d).2.2 L).2.2.2.2.1
  exact ⟨hi', hmass, (hg p d L hu (hsp L) ht).trans
    (mul_le_mul_of_nonneg_left hmass (by positivity))⟩

end Parisi
