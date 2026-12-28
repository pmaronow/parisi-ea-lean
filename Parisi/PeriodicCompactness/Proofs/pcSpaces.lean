module
public import Parisi.PeriodicCompactness.Statements.Limits

namespace Parisi.PeriodicCompactness.Proofs

open MeasureTheory Filter Set Topology TopologicalSpace
open Parisi Parisi.Contracts

private theorem pc_spin_law_polish (d : Dim) : PolishSpace (Law (Spin (Lattice d))) :=
  SpinGlass.state_polish d.val

private theorem pc_spin_law_borel (hw : WeakLawsStatement) (d : Dim) :
    BorelSpace (Law (Spin (Lattice d))) :=
  (hw.1 (Spin (Lattice d))).1

private theorem pc_donor_disorder_polish (d : Dim) :
    PolishSpace (SpinGlass.Disorder (SpinGlass.Lattice d.val)) := by
  infer_instance

private theorem pc_donor_joint_polish (d : Dim) :
    PolishSpace (SpinGlass.DisorderState d.val) := by
  have : PolishSpace (SpinGlass.State (SpinGlass.Lattice d.val)) :=
    SpinGlass.state_polish d.val
  have : PolishSpace (SpinGlass.Disorder (SpinGlass.Lattice d.val)) :=
    pc_donor_disorder_polish d
  infer_instance

private theorem pc_public_disorder_polish (d : Dim) :
    PolishSpace (Disorder d (Lattice d)) := by
  infer_instance

private theorem pc_public_disorder_borel (d : Dim) :
    BorelSpace (Disorder d (Lattice d)) := by
  infer_instance

public theorem pcSpaces : Parisi.pcSpacesStatement := by
  unfold Parisi.pcSpacesStatement
  intro hw d
  have hP : PolishSpace (Law (Spin (Lattice d))) := pc_spin_law_polish d
  have hB : BorelSpace (Law (Spin (Lattice d))) := pc_spin_law_borel hw d
  have hD : PolishSpace (Disorder d (Lattice d)) := pc_public_disorder_polish d
  have hDB : BorelSpace (Disorder d (Lattice d)) := pc_public_disorder_borel d
  refine ⟨pc_donor_joint_polish d, ?_, ?_⟩
  · infer_instance
  · infer_instance

end Parisi.PeriodicCompactness.Proofs
