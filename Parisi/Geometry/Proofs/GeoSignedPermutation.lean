module
public import Parisi.Geometry.Statements.Metrics

namespace Parisi.Geometry.Proofs

open Parisi

private theorem summand_signedPerm {d : Dim} {L : Side} (π : Equiv.Perm (Axis d))
    (b : Axis d → Bool) (x y : Torus d L) (i : Axis d) :
    min (permuteAxes π b x i - permuteAxes π b y i).val
        (permuteAxes π b y i - permuteAxes π b x i).val
      = min (x (π i) - y (π i)).val (y (π i) - x (π i)).val := by
  cases h : b i
  · simp [permuteAxes, h]
  · simp only [permuteAxes, h, ite_true, neg_sub_neg]
    exact min_comm _ _

public theorem GeoSignedPermutation : Parisi.GeoSignedPermutationStatement := by
  intro d L π b x y
  unfold torusDist
  calc ∑ i, min (permuteAxes π b x i - permuteAxes π b y i).val
            (permuteAxes π b y i - permuteAxes π b x i).val
      = ∑ i, min (x (π i) - y (π i)).val (y (π i) - x (π i)).val :=
        Finset.sum_congr rfl (fun i _ => summand_signedPerm π b x y i)
    _ = ∑ j, min (x j - y j).val (y j - x j).val :=
        Equiv.sum_comp π (fun j => min (x j - y j).val (y j - x j).val)

end Parisi.Geometry.Proofs
