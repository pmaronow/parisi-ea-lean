module
public import Parisi.GlobalJensen.Assembly.Pointwise
public import Parisi.GlobalJensen.Assembly.Integration
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem globalJensenPackage_of_identity_average_meanBound
    (hid : globalJensenIdentityStatement) (ha : globalJensenAverageStatement)
    (hb : globalJensenMeanBoundStatement) : GlobalJensenPackageStatement := by
  intro ht hr p d L i j
  have he := hid ht hr p d L i j
  refine ⟨he, ?_⟩
  intro b h
  exact (ha hr d L i j (fixedPoint p) (finite p d L) he).trans
    (hb (Torus d L) (fun x => mse p (finite p d L) (neighbors x) i j) b h)

theorem globalJensenPackage_of_leaves
    (hc : globalJensenColumnStatement)
    (hs : globalJensenCenteredSquareStatement)
    (hw : globalJensenWindowTestStatement)
    (hb : globalJensenReplicaBoundedStatement)
    (hm : globalJensenIntegralMeanStatement) : GlobalJensenPackageStatement :=
  globalJensenPackage_of_identity_average_meanBound
    (globalJensenIdentity_of_column hc)
    (globalJensenAverage_of_pointwise_integrable_integralMean
      (globalJensenPointwise_of_centeredSquare hs)
      (globalJensenIntegrable_of_windowTest_replicaBounded hw hb) hm)
    globalJensenMeanBound

end Parisi
