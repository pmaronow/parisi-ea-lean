module
public import Parisi.PinSeries.Statements.Finite

namespace Parisi.PinSeries.Proofs

private lemma lin_sum_rows {ι I : Type} [Fintype I] (s : Finset ι)
    (a : ι → I → ℝ) (z : I → ℝ) :
    Parisi.Local.lin (fun j => ∑ r ∈ s, a r j) z = ∑ r ∈ s, Parisi.Local.lin (a r) z := by
  simp only [Parisi.Local.lin, Finset.sum_mul]
  exact Finset.sum_comm

private lemma scalar_identity (P Z T : ℝ) (n : ℕ) (q : ℝ) (hP : 0 < P) (hZ : 0 < Z) :
    (P / Z) ^ (-q) * (T / Z ^ n) =
      T * (Real.exp ((q - n) * Real.log Z) * Real.exp ((-q) * Real.log P)) := by
  have hZn : Z ^ n = Real.exp (n * Real.log Z) := by
    rw [Real.exp_nat_mul, Real.exp_log hZ]
  have hpow : (P / Z) ^ (-q) = Real.exp ((Real.log P - Real.log Z) * (-q)) := by
    rw [Real.rpow_def_of_pos (div_pos hP hZ), Real.log_div hP.ne' hZ.ne']
  have hexp : Real.exp ((Real.log P - Real.log Z) * (-q)) / Real.exp (n * Real.log Z)
      = Real.exp ((q - n) * Real.log Z) * Real.exp ((-q) * Real.log P) := by
    rw [← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  rw [hpow, hZn, ← hexp]
  ring

private lemma tuple_sum {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (n : ℕ) (A : T × J → I → ℝ) (w : J → ℝ) (v : Fin n → T) (z : I → ℝ) :
    ∑ l : Fin n → J, ∏ r, w (l r) * Real.exp (Parisi.Local.lin (A (v r, l r)) z) =
      ∏ r, psZ (fun j => A (v r, j)) w z := by
  simp only [psZ]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private lemma block_factor {d : Dim} {L : Side} {I J : Type} [Fintype I] [Fintype J]
    (A : PsRows d L I J) (w : J → ℝ) (B : Finset (Torus d L)) (q : ℝ) {n : ℕ}
    (v : Fin n → PsSpin d L) (z : I → ℝ) (l : Fin n → J) :
    (∏ r, w (l r)) * (psBlock A w B q v l).f z =
      (∏ r, w (l r) * Real.exp (Parisi.Local.lin (A (v r, l r)) z)) *
        (Real.exp ((q - n) * Real.log (psZ A (psWeights d L w) z)) *
          Real.exp ((-q) * Real.log (psZ A (psPinned B w) z))) := by
  have hlin : Parisi.Local.lin (fun j => ∑ r, A (v r, l r) j) z =
      ∑ r, Parisi.Local.lin (A (v r, l r)) z :=
    lin_sum_rows Finset.univ (fun r => A (v r, l r)) z
  simp only [psBlock, PsBlock.f]
  rw [hlin, Real.exp_add, Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]
  ring

public theorem PsProductBlock : Parisi.PsProductBlockStatement := by
  unfold Parisi.PsProductBlockStatement
  intro hpos hbase d L I J _ _ A w B hw n q v z
  unfold Parisi.PsZPositiveStatement at hpos
  unfold Parisi.PsBaseWeightsStatement at hbase
  dsimp only
  obtain ⟨hWb, hPb⟩ := hbase d L J w hw B
  have hZ : 0 < psZ A (psWeights d L w) z := hpos I (PsSpin d L × J) A (psWeights d L w) hWb z
  have hP : 0 < psZ A (psPinned B w) z := hpos I (PsSpin d L × J) A (psPinned B w) hPb z
  rw [Finset.sum_congr rfl (fun l _ => block_factor A w B q v z l), ← Finset.sum_mul,
    tuple_sum n A w v z]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact scalar_identity _ _ _ n q hP hZ

end Parisi.PinSeries.Proofs
