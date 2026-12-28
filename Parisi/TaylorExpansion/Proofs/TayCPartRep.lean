module
public import Parisi.TaylorExpansion.Statements.Correction

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

public theorem TayCPartRep : Parisi.TayCPartRepStatement := by
  intro d L hF m n v R C P b s h _hm hloc hh hhb hhs c G hG
  obtain ⟨hWeak, hOne, -, hAdd, hMul, hScal, hShift, hSwap, -⟩ := hF
  obtain ⟨hPV, hPW, hPM⟩ := hloc

  have hP : Parisi.tayRep (n+4*m) (4*m) (4*R+1) (wordCost C n m) P.value := by
    unfold Parisi.tayRep
    exact ⟨P, hPV, hPW, hPM, rfl⟩

  have hPsh : Parisi.tayRep (n+4*m) (4*m) (4*R+1+radius h) (wordCost C n m)
      (fun σ x => P.value σ (x+h)) :=
    hShift (n+4*m) (4*m) (4*R+1) (wordCost C n m) P.value h hP
  have hPs : Parisi.tayRep (n+4*m) (4*m) (8*R+4*m+3) (wordCost C n m)
      (fun σ x => P.value σ (x+h)) :=
    hWeak (n+4*m) (4*m) (4*R+1+radius h) (n+4*m) (4*m) (8*R+4*m+3)
      (wordCost C n m) (wordCost C n m) _ hPsh
      (le_refl _) (le_refl _) (by omega) (le_refl _)

  have hO : Parisi.tayRep (n+4*m) (4*m) (8*R+4*m+3) 1 (fun _ _ => (1:ℝ)) :=
    hWeak (n+4*m) 0 0 (n+4*m) (4*m) (8*R+4*m+3) 1 1 _ (hOne (n+4*m))
      (le_refl _) (by omega) (by omega) (le_refl _)

  have hA : Parisi.tayRep (n+4*m) (4*m) (8*R+4*m+3) (1 + wordCost C n m)
      (fun σ x => 1 + P.value σ (x+h)) :=
    hAdd (n+4*m) (4*m) (8*R+4*m+3) 1 (wordCost C n m) _ _ hO hPs

  have hProd : Parisi.tayRep (n+4*m) (v+4*m) (8*R+4*m+3)
      (c * (1 + wordCost C n m))
      (fun σ x => G σ x * (1 + P.value σ (x+h))) :=
    hMul (n+4*m) v (4*m) (8*R+4*m+3) c (1 + wordCost C n m) G _ hG hA

  have hSw0 : Parisi.tayRep (n+4*m) v (8*R+4*m+3) c
      (fun σ x => Parisi.Spatial.swapTest (x+(h+b)) (x+(h+b+s)) (fun τ => G τ x) σ) :=
    hSwap (n+4*m) v (8*R+4*m+3) c G (h+b) (h+b+s) hG (by omega) (by omega)

  have hfun : (fun σ x => Parisi.Spatial.swapTest (x+(h+b)) (x+(h+b+s))
      (fun τ => G τ x) σ) =
      (fun σ x => Parisi.Spatial.oneSwap b s (x+h) (fun τ => G τ x) σ) := by
    funext σ x
    simp only [Parisi.Spatial.oneSwap, add_assoc]
  have hSw : Parisi.tayRep (n+4*m) v (8*R+4*m+3) c
      (fun σ x => Parisi.Spatial.oneSwap b s (x+h) (fun τ => G τ x) σ) := by
    rw [hfun] at hSw0
    exact hSw0

  have hNeg : Parisi.tayRep (n+4*m) v (8*R+4*m+3) (|(-1:ℝ)| * c)
      (fun σ x => (-1:ℝ) * Parisi.Spatial.oneSwap b s (x+h) (fun τ => G τ x) σ) :=
    hScal (n+4*m) v (8*R+4*m+3) c (-1) _ hSw
  have hNegW : Parisi.tayRep (n+4*m) (v+4*m) (8*R+4*m+3) (|(-1:ℝ)| * c)
      (fun σ x => (-1:ℝ) * Parisi.Spatial.oneSwap b s (x+h) (fun τ => G τ x) σ) :=
    hWeak (n+4*m) v (8*R+4*m+3) (n+4*m) (v+4*m) (8*R+4*m+3)
      (|(-1:ℝ)| * c) (|(-1:ℝ)| * c) _ hNeg (le_refl _) (by omega) (le_refl _) (le_refl _)

  have hTot : Parisi.tayRep (n+4*m) (v+4*m) (8*R+4*m+3)
      (c * (1 + wordCost C n m) + |(-1:ℝ)| * c)
      (fun σ x => G σ x * (1 + P.value σ (x+h)) +
        (-1:ℝ) * Parisi.Spatial.oneSwap b s (x+h) (fun τ => G τ x) σ) :=
    hAdd (n+4*m) (v+4*m) (8*R+4*m+3) (c * (1 + wordCost C n m)) (|(-1:ℝ)| * c)
      _ _ hProd hNegW
  have hmass : c * (1 + wordCost C n m) + |(-1:ℝ)| * c
      = c * (2 + wordCost C n m) := by
    rw [abs_neg, abs_one]
    ring
  have hfin : (fun σ x => G σ x * (1 + P.value σ (x+h)) +
        (-1:ℝ) * Parisi.Spatial.oneSwap b s (x+h) (fun τ => G τ x) σ) =
      Parisi.tayCPart P b s h G := by
    funext σ x
    simp only [Parisi.tayCPart, neg_one_mul, sub_eq_add_neg]
  rw [hmass, hfin] at hTot
  exact hTot

end Parisi.TaylorExpansion.Proofs
