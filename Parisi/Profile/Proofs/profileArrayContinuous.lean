module
public import Parisi.Profile.Statements.Arrays

namespace Parisi.Profile.Proofs

private theorem sign_continuous_aux : Continuous (Parisi.sign) :=
  continuous_of_discreteTopology

private theorem spin_eval_continuous_aux {V : Type} (a : ℕ) (x : V) :
    Continuous (fun σ : ℕ → Parisi.Spin V => σ a x) :=
  (continuous_apply x).comp (continuous_apply a)

private theorem term_continuous_aux {V : Type} (w : V → ℝ) (a b : ℕ) (x : V) :
    Continuous (fun σ : ℕ → Parisi.Spin V =>
      w x * (Parisi.sign (σ a x) * Parisi.sign (σ b x))) :=
  continuous_const.mul
    ((sign_continuous_aux.comp (spin_eval_continuous_aux a x)).mul
      (sign_continuous_aux.comp (spin_eval_continuous_aux b x)))

private theorem weighted_continuous_aux {V : Type} [Fintype V] (w : V → ℝ) (a b : ℕ) :
    Continuous (fun σ : ℕ → Parisi.Spin V => Parisi.weighted w σ a b) := by
  unfold Parisi.weighted Parisi.u
  exact continuous_finsetSum _ (fun x _ => term_continuous_aux w a b x)

private theorem clip_continuous_aux (C : Parisi.Local.Radius) :
    Continuous (Parisi.Local.clip C) := by
  unfold Parisi.Local.clip
  exact continuous_projIcc

public theorem profileArrayContinuous : Parisi.profileArrayContinuousStatement := by
  intro V _inst C w
  show Continuous (fun σ : ℕ → Parisi.Spin V =>
    fun a b => Parisi.Local.clip C (Parisi.weighted w σ a b))
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact (clip_continuous_aux C).comp (weighted_continuous_aux w a b)

end Parisi.Profile.Proofs
