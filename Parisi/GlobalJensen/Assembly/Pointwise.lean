module
public import Parisi.GlobalJensen.Statements.Pointwise

@[expose] public section
namespace Parisi

theorem globalJensenIdentity_of_column
    (hc : globalJensenColumnStatement) : globalJensenIdentityStatement := by
  intro ht hr p d L i j σ
  have rows := (ht p d L).2.2.1
  have hw := (hr.2.2.2.1 (Torus d L) (whole d L)).2.2.2 σ i j
  calc
    (window (whole d L) σ i j).val = mean (u σ i j) := hw
    _ = mean fun x => (window (neighbors x) σ i j).val :=
      hc (Torus d L) (torusK d L) (fun y => (rows y).2.1) σ i j _
        (fun x => (rows x).2.2.2 σ i j)

theorem globalJensenPointwise_of_centeredSquare
    (hs : globalJensenCenteredSquareStatement) : globalJensenPointwiseStatement := by
  intro d L i j q h σ
  rw [h σ]
  exact hs (Torus d L) (fun x => (window (neighbors x) σ i j).val) q.val

end Parisi
