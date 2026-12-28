module
public import Parisi.SwapRemainder.Statements.PinSum

namespace Parisi.SwapRemainder.Proofs

private theorem hits_sq_self {d : Dim} {L : Side} (n k : ℕ) (B : Finset (Torus d L))
    (σ : Spatial.Config d L) :
    Spatial.hits n k B σ ^ 2 = Spatial.hits n k B σ := by
  simp only [Spatial.hits]
  split_ifs <;> norm_num

private theorem first_const {d : Dim} {L : Side} (n : ℕ) :
    Spatial.First n (fun _ : Spatial.Config d L => (1:ℝ)) :=
  fun _ _ _ => rfl

private theorem expect_one {d : Dim} {L : Side} (p : Parameters) (i : Spatial.System)
    (hfin : sRFinite (Spatial.expect (d := d) (L := L) p i ∅)) (n : ℕ) :
    Spatial.expect p i ∅ (fun _ : Spatial.Config d L => (1:ℝ)) = 1 := by
  obtain ⟨q, _, hq1, hrep⟩ := hfin n
  rw [hrep (fun _ => 1) (first_const n)]
  simpa using hq1

public theorem SRPinSquare : Parisi.SRPinSquareStatement := by
  intro p c D J d L i hfin hw B m n k hreg x
  have hinj : Function.Injective (fun z : Torus d L => x + z) :=
    add_right_injective x
  have hcard : (Spatial.shiftPins x B).card = B.card :=
    Finset.card_image_of_injective B hinj
  have hreg' : Spatial.regime d J m (Spatial.shiftPins x B).card n := by
    rw [hcard]
    exact hreg
  have hpin : Spatial.pinSumFacts p c D i (Spatial.shiftPins x B) J m n :=
    hw (Spatial.shiftPins x B) m n hreg'
  have h2 := hpin.2.1 (fun _ => 1) (first_const n) k
  have hone := expect_one (d := d) (L := L) p i hfin n
  simp only [abs_one, mul_one] at h2
  rw [hcard, hone, mul_one] at h2
  have hsq : (fun σ => Parisi.sRHits n k B σ x ^ 2) =
      (fun σ => Spatial.hits n k (Spatial.shiftPins x B) σ) := by
    funext σ
    exact hits_sq_self n k (Spatial.shiftPins x B) σ
  have e1 : Spatial.expect p i ∅ (fun σ => Parisi.sRHits n k B σ x ^ 2) =
      Spatial.expect p i ∅ (fun σ => Spatial.hits n k (Spatial.shiftPins x B) σ) :=
    congrArg (Spatial.expect p i ∅) hsq
  exact e1.trans_le h2

end Parisi.SwapRemainder.Proofs
