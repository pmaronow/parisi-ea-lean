module
public import Parisi.Factor.Statements.Field

@[expose] public section
namespace Parisi

theorem faVector_of_energy (fiber : faFiberStatement) (count : faIncidenceStatement)
    (row : faRowEnergyStatement)
    (total : faEnergySumStatement) (field : faFieldSumStatement)
    (scale : faBlockScaleStatement) : faVectorStatement := by
  intro V _ _ p K C M ψ hK hC hψ x y
  have hd := total V p C (x-y) (fun i => faY p K x i - faY p K y i)
    (fun i => row V p K C i x y hK (hC i)) (count V (x-y) (fiber V))
  exact (field V p K M ψ x y hψ).trans (scale V p C M (x-y) _ hd)

end Parisi
