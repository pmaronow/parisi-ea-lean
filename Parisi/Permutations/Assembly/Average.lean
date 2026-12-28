module
public import Parisi.Permutations.Statements.Average

public section
namespace Parisi
open Local

theorem permAverageEntry_of_orbit (hv : PermAverageValidStatement)
    (ho : PermAverageOrbitStatement) (ht : PermAverageTotalStatement)
    (hf : PermFlatValueStatement) : PermAverageEntryStatement := by
  intro V _ _ K hN hK i j hij
  let _ : Nonempty V := ⟨i⟩
  rw [hf V (permAverage K) hN (hv V K hK).2.2 (ho V K) i j hij, ht V K]

theorem permFreeAverage_of_jensen (hv : PermRelabelValidStatement)
    (hb : PermBondFactsStatement) (hr : PermFreeRelabelStatement)
    (ha : PermAverageBondsStatement) (hj : PermJensenStatement) : PermFreeAverageStatement := by
  intro hc p V _ _ K hK
  rw [ha p V K]
  exact hj (Equiv.Perm V) (Edge V) (free (fun _ => p.γ))
    (fun π => permBonds p (permRelabel K π)) _ (hc V _ (fun _ => p.hγ.le)).1
    (fun π => (hb p V _ (hv V K π hK)).1) (hr p V K)

end Parisi
