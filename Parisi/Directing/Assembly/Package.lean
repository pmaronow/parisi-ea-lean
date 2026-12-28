module
public import Parisi.Directing.Assembly.Fixed
public import Parisi.Directing.Assembly.Moments
public import Parisi.Directing.Assembly.Sampling
public import Parisi.Directing.Assembly.Selection
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem directingPackage_of_witness (hd : DirWitnessStatement) (hu : DirUniqueStatement)
    (hs : DirSelectedStatement) (hp : DirRepresentedStatement) : DirectingPackageStatement := by
  intro hh hc hr hw ν
  obtain ⟨D, hD, hpair⟩ := hd hh hc hr hw ν
  have hex : ∃! Q, PairMoments (rpc ν) Q :=
    ⟨directingPairs D, hpair, fun Q h => hu hw _ Q _ h hpair⟩
  obtain ⟨hq, huniq⟩ := hs ν hex
  refine ⟨hq, huniq, ⟨D, hD⟩, ?_⟩
  intro E _ _ _ _ _ _ D' hD'
  exact huniq _ (hp hr hw E (rpc ν) D' hD')

theorem directingPackage_of_leaves (hprod : DirPullProductStatement) (hslot : DirSlotLawStatement)
    (hsplit : DirSplitStatement) (heval : DirEvalStatement) (hproj : DirProjectStatement)
    (hcoord : DirCoordinatesStatement) (hbind : DirBindStatement) : DirectingPackageStatement := by
  have hfixed := dirFixed_of_split (dirStreamIntegrable_of_pullProduct hprod) hsplit hslot
  have htest : DirTestMomentsStatement := @dirTestMoments_of_diag (@dirDiag_of_eval heval)
  have hu := dirUnique_of_testMoments htest hproj dirNested_of_weak
  have hs := dirSampling_of_coordinates hcoord
  have ht := dirRealTest_of_pullProduct hcoord hprod
  have hm := dirMixed_of_bind hcoord hs ht dirTestPullback_of_signed hbind
  have hp := dirRepresented_of_mixed hcoord hs hfixed hm heval
  have hd := dirWitness_of_represented dirHilbertSpace_of_basis hp
  exact directingPackage_of_witness hd hu dirSelected_of_unique hp

end Parisi
