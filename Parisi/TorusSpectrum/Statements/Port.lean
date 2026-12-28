module
public import Parisi.TorusSpectrum.Statements.Fourier
public import Parisi.Vendor.Fourier.PaperLib.Analysis.Fourier.DiscreteTorus

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def TSCharacterStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k x : Torus d L), wave k x = ZMod.piAddChar L.val k x

def TSCharactersToWaveStatement : Prop :=
  TSCharacterStatement → TSWaveStatement

def TSForwardStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L) (k : Torus d L),
    ft v k = ZMod.piDFT (fun x => (v x : ℂ)) k / (Fintype.card (Torus d L) : ℂ)

def TSForwardAdapterStatement : Prop :=
  TSCharacterStatement → TSWaveStatement → TSForwardStatement

def TSInverseSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (g : Torus d L → ℂ) (x : Torus d L),
    ZMod.piIDFT g x = ∑ k, (g k / (Fintype.card (Torus d L) : ℂ)) * wave k x

def TSInverseSumAdapterStatement : Prop :=
  TSCharacterStatement → TSInverseSumStatement

def TSInversionAdapterStatement : Prop :=
  TSForwardStatement → TSInverseSumStatement → TSInversionStatement

def TSSynthesisAdapterStatement : Prop :=
  TSForwardStatement → TSInverseSumStatement → TSSynthesisStatement

def TSParsevalAdapterStatement : Prop :=
  TSForwardStatement → TSParsevalStatement

def TSShiftAdapterStatement : Prop :=
  TSCharacterStatement → TSWaveStatement → TSForwardStatement → TSShiftStatement

end Parisi
