module
public import Parisi.GibbsSpecification.Assembly.Continuity
public import Parisi.GibbsSpecification.Assembly.Coordinates
public import Parisi.GibbsSpecification.Assembly.Energy
public import Parisi.GibbsSpecification.Assembly.Range
public import Parisi.GibbsSpecification.Assembly.Finite
public import Parisi.GibbsSpecification.Assembly.Projection
public import Parisi.GibbsSpecification.Assembly.Lift
public import Parisi.GibbsSpecification.Assembly.Support
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem gibbsSpecificationPackage_of_leaves
    (c1 : GSCylinderStatement) (c2 : GSClopenMassStatement)
    (c3 : GSEnergyContinuousStatement) (c4 : GSWeightsStatement)
    (c5 : GSPatchStatement) (c6 : GSAtomIntegralStatement) (c7 : GSRegularBoundStatement)
    (d1 : GSUnitsStatement) (d2 : GSPairStatement) (d3 : GSDisplacementStatement)
    (d4 : GSCodecStatement) (d5 : GSMapsStatement)
    (e1 : GSIncidentSumStatement) (e2 : GSBondTermStatement)
    (e3 : GSRegroupStatement) (e4 : GSFiniteMassStatement)
    (r1 : GSKernelStatement) (r2 : GSShortStatement) (r3 : GSReflectStatement)
    (r4 : GSLocalKernelStatement) (r5 : GSTailStatement) (r6 : GSReducePairStatement)
    (r7 : GSRepeatReadStatement) (r8 : GSCutStatement) (r9 : GSDeletedStatement)
    (f1 : GSProbeStatement) (f2 : GSUpdateStatement) (f3 : GSCutZeroStatement)
    (f4 : GSSideTransferStatement)
    (p1 : GSIndexStatement) (p2 : GSVarianceStatement) (p3 : GSRescaleStatement)
    (p4 : GSProductStatement) (p5 : GSSparseStatement)
    (l1 : GSSelectStatement) (l2 : GSExtractStatement)
    (s1 : GSCylinderAdapterStatement) (s2 : GSSupportAdapterStatement) :
    GibbsSpecificationPackageStatement := by
  intro hg hk hw _hrep
  have a := gsAnalytic_of_continuity c1 c2 c3 c4 c5 c6 c7
  have c := gsCoordinates_of_units d1 d2 d3 d4 d5
  have e := gsEnergy_of_incidence hk c.1 e1 e2 e3 e4
  have r := gsRange_of_short c r1 r2 r3 r4 r5 r6 r7 r8 r9
  have f := gsFinite_of_update hg hk hw a e r f1 f2 f3 f4
  have p := gsProjection_of_product hk c r e p1 p2 p3 p4 p5
  have l := gsLift_of_extract hw c r p l1 l2
  exact gibbsSpecification_of_windowTest
    (gsWindowTest_of_adapters a c.2.2.2.2 r.1 f l f1 s1 s2) f.2.2

end Parisi
