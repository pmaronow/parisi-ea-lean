module
public import Parisi.RetentionIdentity.Statements.Scale

namespace Parisi.RetentionIdentity.Proofs

open Parisi Local

private theorem edgeEntry_div {W : Type} (K : Profile W) (c : ℝ) (e : Edge W) :
    edgeEntry (fun i j => K i j / c) e = edgeEntry K e / c := by
  obtain ⟨b, hb⟩ := e
  induction b using Sym2.inductionOn with
  | hf i j =>
    simp only [edgeEntry, Sym2.lift_mk]
    ring

private theorem riVariance_scale {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (x a : ℝ) (ha : 0 < a) (s : Finset V) (e : Edge s) :
    riVariance p (retained K x s) e = a / x * riVariance p (retained K a s) e := by
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  show p.t * edgeEntry (fun i j => K i.val j.val / x) e
      = a / x * (p.t * edgeEntry (fun i j => K i.val j.val / a) e)
  rw [edgeEntry_div, edgeEntry_div]
  linear_combination (-(p.t * edgeEntry (fun i j => K i.val j.val) e * x⁻¹)) * hinv

private theorem riD_eq_free {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) :
    riD p K = Local.free (fun _ => p.γ) (riVariance p K) := rfl

public theorem riScalePath : Parisi.riScalePathStatement := by
  unfold Parisi.riScalePathStatement
  intro p V _ _ K s a ha x
  have hvar : riVariance p (retained K x s)
      = fun e => a / x * riVariance p (retained K a s) e :=
    funext (riVariance_scale p K x a ha s)
  rw [riD_eq_free, hvar]

end Parisi.RetentionIdentity.Proofs
