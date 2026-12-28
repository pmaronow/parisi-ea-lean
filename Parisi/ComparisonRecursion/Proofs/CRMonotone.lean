module
public import Parisi.ComparisonRecursion.Statements.Scale

namespace Parisi.ComparisonRecursion.Proofs

private theorem disc_mono_of_facts {p : Parisi.Parameters} {d : Parisi.Dim} {L : Parisi.Side}
    {B : Finset (Torus d L)} (h : Parisi.Spatial.discrepancyFacts p B)
    {n v R n' v' R' : ℕ} (hn : n ≤ n') (hv : v ≤ v') (hR : R ≤ R') :
    Parisi.Spatial.discrepancy p B n v R ≤ Parisi.Spatial.discrepancy p B n' v' R' :=
  ((h n v R).2.2.2 n' v' R' hn hv hR)

private theorem enlarge_le_succ (c m n : ℕ) :
    Parisi.Spatial.enlarge c m n ≤ Parisi.Spatial.enlarge (c+1) m n := by
  unfold Parisi.Spatial.enlarge
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ c)) n

private theorem growRadius_le_succ_R (c m R : ℕ) :
    Parisi.Spatial.growRadius c m R ≤ Parisi.Spatial.growRadius c m (R+1) := by
  unfold Parisi.Spatial.growRadius
  exact Nat.mul_le_mul_left _ (by omega)

private theorem gSum_nonneg {p : Parisi.Parameters} {d : Parisi.Dim} {L : Parisi.Side}
    (hb : Parisi.CRBase p d L) :
    0 ≤ Parisi.Spatial.gSum p d L := by
  unfold Parisi.Spatial.gSum
  exact add_nonneg (hb.grad _) (hb.grad _)

public theorem CRMonotone : Parisi.CRMonotoneStatement := by
  unfold Parisi.CRMonotoneStatement Parisi.CRFitStatement
  intro hroom p d L B c K m n v R hb hm he0 he1
  unfold Parisi.CRRoomStatement at hroom
  obtain ⟨hA1, hA2, hA3⟩ := hroom c m n v R hm
  have hF : Parisi.Spatial.discrepancyFacts p B := (hb.sup B).1
  have hg : 0 ≤ Parisi.Spatial.gSum p d L := gSum_nonneg hb
  have hdpos : (0:ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos

  have hR1 : Parisi.Spatial.growRadius c m R ≤ Parisi.Spatial.growRadius (c+1) m R :=
    (growRadius_le_succ_R c m R).trans hA3
  constructor
  ·
    have hD : Parisi.Spatial.discrepancy p B (Parisi.Spatial.enlarge c m n)
        (Parisi.Spatial.enlarge c m v) (Parisi.Spatial.growRadius c m R) ≤
        Parisi.Spatial.discrepancy p B (Parisi.Spatial.enlarge (c+1) m n)
        (Parisi.Spatial.enlarge (c+1) m v) (Parisi.Spatial.growRadius (c+1) m R) :=
      disc_mono_of_facts hF (enlarge_le_succ c m n) (enlarge_le_succ c m v) hR1
    have hdiv : Parisi.Spatial.discrepancy p B (Parisi.Spatial.enlarge c m n)
        (Parisi.Spatial.enlarge c m v) (Parisi.Spatial.growRadius c m R) / (d.val : ℝ) ≤
        Parisi.Spatial.discrepancy p B (Parisi.Spatial.enlarge (c+1) m n)
        (Parisi.Spatial.enlarge (c+1) m v) (Parisi.Spatial.growRadius (c+1) m R) / (d.val : ℝ) := by
      gcongr
    unfold Parisi.crCharge
    linarith
  ·
    have hD : Parisi.Spatial.discrepancy p B
        (Parisi.Spatial.enlarge c m (n+4*m)) (Parisi.Spatial.enlarge c m (v+6*m+1))
        (Parisi.Spatial.growRadius c m (R+1)) ≤
        Parisi.Spatial.discrepancy p B (Parisi.Spatial.enlarge (c+1) m n)
        (Parisi.Spatial.enlarge (c+1) m v) (Parisi.Spatial.growRadius (c+1) m R) :=
      disc_mono_of_facts hF hA1 hA2 hA3
    have hdiv : Parisi.Spatial.discrepancy p B
        (Parisi.Spatial.enlarge c m (n+4*m)) (Parisi.Spatial.enlarge c m (v+6*m+1))
        (Parisi.Spatial.growRadius c m (R+1)) / (d.val : ℝ) ≤
        Parisi.Spatial.discrepancy p B (Parisi.Spatial.enlarge (c+1) m n)
        (Parisi.Spatial.enlarge (c+1) m v) (Parisi.Spatial.growRadius (c+1) m R) / (d.val : ℝ) := by
      gcongr
    have hw : Parisi.Spatial.eta d * Parisi.Spatial.gSum p d L ≤ 1 * Parisi.Spatial.gSum p d L :=
      mul_le_mul_of_nonneg_right he1 hg
    unfold Parisi.crCharge
    linarith

end Parisi.ComparisonRecursion.Proofs
