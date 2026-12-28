module
public import Parisi.TorusSpectrum.Statements.Port

namespace Parisi.TorusSpectrum.Proofs

open Parisi.Spatial

private theorem piDFT_shift_lift (hchar : Parisi.TSCharacterStatement) (d : Dim) (L : Side)
    (v : Vec d L) (k s : Torus d L) :
    ZMod.piDFT (fun x => ((v (x + s) : ℝ) : ℂ)) k =
      wave k s * ZMod.piDFT (fun x => ((v x : ℝ) : ℂ)) k := by
  have hfun : (fun x => ((v (x + s) : ℝ) : ℂ)) =
      ⇑(ZMod.piTranslate (-s) (WithLp.toLp 2 (fun x => ((v x : ℝ) : ℂ)))) := by
    funext x
    simp [ZMod.piTranslate_apply, sub_neg_eq_add]
  have hlift : ⇑(WithLp.toLp 2 (fun x => ((v x : ℝ) : ℂ))) = fun x => ((v x : ℝ) : ℂ) := rfl
  have hdft := ZMod.piDFT_piTranslate (-s) (WithLp.toLp 2 (fun x => ((v x : ℝ) : ℂ))) k
  have hconj : star (ZMod.piAddChar L.val k (-s)) = ZMod.piAddChar L.val k s := by
    rw [ZMod.star_piAddChar, ZMod.piAddChar_apply, ZMod.piAddChar_apply, neg_dotProduct,
      dotProduct_neg, neg_neg]
  rw [hfun, hdft, hlift, hconj, hchar d L k s]

public theorem TSShiftAdapter : Parisi.TSShiftAdapterStatement := by
  intro hchar _hwave hfwd d L v k s
  have h1 : ft (fun x => v (x + s)) k =
      ZMod.piDFT (fun x => ((v (x + s) : ℝ) : ℂ)) k / (Fintype.card (Torus d L) : ℂ) :=
    hfwd d L (fun x => v (x + s)) k
  have h2 : ft v k = ZMod.piDFT (fun x => ((v x : ℝ) : ℂ)) k / (Fintype.card (Torus d L) : ℂ) :=
    hfwd d L v k
  rw [h1, h2, piDFT_shift_lift hchar d L v k s, mul_div_assoc]

end Parisi.TorusSpectrum.Proofs
