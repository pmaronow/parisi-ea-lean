module
public import Parisi.CavityApproximation.Statements.Square

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

public theorem caMixed : Parisi.caMixedStatement := by
  intro hPA hAI hCC m μ h A B hT j k hj hk hj0 hjk

  have hfun : (fun y => Parisi.caHead hj h y * Parisi.caHead hk h y)
      = fun y => Parisi.caAvg (fun i : Fin j => Parisi.caAvg (fun l : Fin k =>
          Parisi.caProduct h (Fin.castLE hj i) (Fin.castLE hk l) y)) := by
    funext y
    exact hPA m j k hj hk h y

  have hinner : ∀ i : Fin j,
      Integrable (fun y => Parisi.caAvg (fun l : Fin k =>
          Parisi.caProduct h (Fin.castLE hj i) (Fin.castLE hk l) y)) μ ∧
      (∫ y, Parisi.caAvg (fun l : Fin k =>
          Parisi.caProduct h (Fin.castLE hj i) (Fin.castLE hk l) y) ∂μ)
        = Parisi.caAvg (fun l : Fin k =>
            Parisi.caCell A B (Fin.castLE hj i).val (Fin.castLE hk l).val) := by
    intro i
    have h1 := hAI (CaVec m) μ k
      (fun l y => Parisi.caProduct h (Fin.castLE hj i) (Fin.castLE hk l) y)
      (fun l => (hT (Fin.castLE hj i) (Fin.castLE hk l)).1)
    have h2 : (fun l : Fin k => ∫ y, Parisi.caProduct h (Fin.castLE hj i) (Fin.castLE hk l) y ∂μ)
        = fun l : Fin k => Parisi.caCell A B (Fin.castLE hj i).val (Fin.castLE hk l).val :=
      funext fun l => (hT (Fin.castLE hj i) (Fin.castLE hk l)).2
    exact ⟨h1.1, h1.2.trans (congrArg Parisi.caAvg h2)⟩

  have h3 := hAI (CaVec m) μ j
    (fun i y => Parisi.caAvg (fun l : Fin k =>
      Parisi.caProduct h (Fin.castLE hj i) (Fin.castLE hk l) y))
    (fun i => (hinner i).1)
  have h4 : (fun i : Fin j => ∫ y, Parisi.caAvg (fun l : Fin k =>
      Parisi.caProduct h (Fin.castLE hj i) (Fin.castLE hk l) y) ∂μ)
      = fun i : Fin j => Parisi.caAvg (fun l : Fin k => Parisi.caCell A B i.val l.val) :=
    funext fun i => (hinner i).2

  rw [hfun]
  exact ⟨h3.1, h3.2.trans ((congrArg Parisi.caAvg h4).trans (hCC j k hj0 hjk A B))⟩

end Parisi.CavityApproximation.Proofs
