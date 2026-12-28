module
public import Parisi.CavityApproximation.Statements.FiniteDerivative

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

theorem caPath_of_scalar (terms : caTwoTermsStatement) (diff : caScalarDerivStatement)
    (bounds : caScalarBoundsStatement) : caPathStatement := by
  intro n hn h y
  obtain ⟨ha, hb, hf⟩ := terms n hn y
  obtain ⟨h₁, h₂⟩ := diff _ _ ha hb h
  rw [hf]
  exact ⟨h₁, h₂, bounds _ _ ha hb h⟩

theorem caIntegrated_of_path (path : caPathStatement) (meas : caDMeasStatement)
    (under : caUnderStatement) : caIntegratedStatement := by
  intro n hn μ _ hi h
  have d₁ := under _ μ caF caD hi (fun x => (meas n x).1)
    (fun x y => (path n hn x y).2.2.1) (fun x y => (path n hn x y).1)
  have d₂ := under _ μ caD caD2 (fun x => (d₁ x).1) (fun x => (meas n x).2)
    (fun x y => (path n hn x y).2.2.2.2) (fun x y => (path n hn x y).2.1)
  exact ⟨(d₁ h).2.1, (d₂ h).2.1, (d₁ h).2.2,
    integral_nonneg (fun y => (path n hn h y).2.2.2.1), (d₂ h).2.2⟩

theorem caFiniteSmooth_of_integrated (ker : caKernelFactsStatement) (vals : caValuesStatement)
    (integrated : caIntegratedStatement) (lip : caDerivativeLipStatement) :
    caFiniteSmoothStatement := by
  intro p C hC P hP n hn
  have hp := (ker p C n).2.2.2.2 P
  have hv := vals p C hC P hP n hn
  have eq : cavityN p P n = fun h => ∫ y, caF h y ∂caMix p P n :=
    funext fun h => (hv h).2.2.2.1
  rw [eq]
  exact lip _ (fun h => ∫ y, caD h y ∂caMix p P n)
    (fun h => ∫ y, caD2 h y ∂caMix p P n)
    (integrated n hn (caMix p P n) (fun h => (hv h).1))

end Parisi
