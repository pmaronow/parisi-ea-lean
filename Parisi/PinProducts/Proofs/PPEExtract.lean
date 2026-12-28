module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

open Parisi Spatial
open scoped Classical

public theorem PPEExtract : Parisi.PPEExtractStatement := by
  intro d L k T m σ f g hm hfg hmark
  have hsplit_f := Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image m)) (f := f)
  have hsplit_g := Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image m)) (f := g)
  have hout : ∏ x ∈ Finset.univ \ Finset.univ.image m, f x =
      ∏ x ∈ Finset.univ \ Finset.univ.image m, g x :=
    Finset.prod_congr rfl (fun c hc => hfg c (Finset.mem_sdiff.mp hc).2)
  have hMf : ∏ x ∈ Finset.univ.image m, f x = ∏ a, f (m a) :=
    Finset.prod_image (fun x _ y _ h => hm h)
  have hMg : ∏ x ∈ Finset.univ.image m, g x = ∏ a, g (m a) :=
    Finset.prod_image (fun x _ y _ h => hm h)
  have hR : ∏ a : PP.E.Request T, sign (σ a.1 a.2.val) = ∏ i, character (T i) (σ i) := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    unfold character
    exact Finset.prod_coe_sort (T i) (fun z => sign (σ i z))
  have hin : ∏ x ∈ Finset.univ.image m, f x =
      (∏ x ∈ Finset.univ.image m, g x) * ∏ i, character (T i) (σ i) := by
    rw [hMf, hMg, ← hR, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun a _ => hmark a)
  rw [← hsplit_f, ← hsplit_g, hin, hout]
  ring

end Parisi.PinProducts.Proofs
