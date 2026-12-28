module
public import Parisi.Factor.Statements.Estimate

@[expose] public section
namespace Parisi
open Local

theorem faRealBound_of_width (cov : faCovMaxStatement) (width : faWidthStatement) :
    faRealBoundStatement := by
  intro hG D hD cmp V _ _ _ p K n F s L Q P W hK hs hL hF hW hj hv hw
  let θ := faTheta (faRealCov Q K F W)
  obtain ⟨hi, hc⟩ := cmp V n K F s L θ W P hj.2.2.2 hF hW
  have h := (cov V p n K F Q P W hj hv hw hi).trans hc
  have hb := (width hG V n K (s*L) hK (mul_nonneg hs hL)).2
  exact (h.trans (mul_le_mul_of_nonneg_left hb hD.le)).trans_eq (mul_assoc _ _ _).symm

theorem faComponent_of_real (proj : faProjectionStatement) (vec : faVectorStatement)
    (bound : faRealBoundStatement) : faComponentStatement := by
  intro hG D hD cmp V _ _ _ p K C n F L M φ Q P π hK hC hL hM hF hφ hj hs hw ht hπ
  obtain ⟨hψ, hr, he⟩ := proj V p K n F φ Q P π M hπ hφ hs hw ht
  have hv := vec V p K C M (faProject π φ) hK hC hψ
  have hn : 0 ≤ faScale p C M :=
    mul_nonneg hM (le_max_of_le_left (Real.sqrt_nonneg _))
  simp_rw [he]
  exact bound hG D hD cmp V p K n F _ L Q P _ hK hn hL hF hv hj hs hr

theorem faUniform_of_components (law : faLawStatement) (spin : faSpinDataStatement)
    (field : faFieldDataStatement) (transfer : faTransferStatement)
    (component : faComponentStatement) (normalize : faNormalizeStatement) :
    faUniformStatement := by
  intro D hD cmp hG hg hr p C n L M _ hL hM B
  constructor
  · have hn : 0 ≤ faScale p C M :=
      mul_nonneg hM (le_max_of_le_left (Real.sqrt_nonneg _))
    have ha : 0 ≤ faCost D n (faScale p C M) L :=
      mul_nonneg hD.le (mul_nonneg (mul_nonneg hn hL) (Nat.cast_nonneg _))
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_two ha)
  intro V _ _ _ K F φ hK hC hF hφ
  obtain ⟨Q, P, hj⟩ := law hg hr V p K
  have hs := spin V p K n F Q hj.1
  have hw := field hG V p K M φ Q P hj hM hφ
  have ht := transfer V p K n F φ Q P hj hs hw
  have parts := fun π => component hG D hD cmp V p K C n F L M φ Q P π
    hK hC hL hM hF hφ hj hs hw ht
  exact ⟨fun i => (ht i).1, normalize V (fun i => factorCov p K i F φ)
    (faCost D n (faScale p C M) L) _ (Real.sqrt_nonneg (thin K))
    (parts Complex.reCLM Complex.abs_re_le_norm) (parts Complex.imCLM Complex.abs_im_le_norm)⟩

end Parisi
