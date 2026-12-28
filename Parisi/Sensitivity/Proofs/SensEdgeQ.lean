module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private lemma feature_edge_eq {V : Type} (σ : Spin V) (i j : V) (e : Edge V)
    (he : e.val = s(i, j)) : feature σ (Sum.inr e) = sign (σ i) * sign (σ j) := by
  simp only [feature, edgeSign, Sum.elim_inr]
  rw [he, Sym2.lift_mk]

private lemma sensLawSq_edge_eq {V : Type} [Fintype V] [DecidableEq V] (i j : V) (e : Edge V)
    (he : e.val = s(i, j)) (G : Law (Spin V)) :
    sensLawSq (Sum.inr e) G = Parisi.twoPoint G i j ^ 2 := by
  simp only [sensLawSq, Parisi.twoPoint, feature_edge_eq _ i j e he]

public theorem SensEdgeQ : Parisi.SensEdgeQStatement := by
  intro hR p V hf hd K i j e he
  rw [← hR p V K (Sum.inr e)]
  unfold Parisi.Local.pairQ
  congr 1
  funext G
  exact sensLawSq_edge_eq i j e he G

end Parisi.Sensitivity.Proofs
