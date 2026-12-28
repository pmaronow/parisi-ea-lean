module
public import Parisi.PinSeries.Statements.Common
public import Parisi.Core.Interface
public import Parisi.Spatial.Interface

@[expose] public section
namespace Parisi
open Contracts

def PsTupleLawStatement : Prop :=
  ReplicasStatement → PsTupleStatement

def PsTestLawStatement : Prop :=
  PsTupleStatement → PsTestStatement

def PsAmbientLawStatement : Prop :=
  AuxKernelStatement → PsTestStatement → PsAmbientStatement

end Parisi
