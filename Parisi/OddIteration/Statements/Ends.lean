module
public import Parisi.Spatial.Iteration

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def oiEProductStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H K : Form d L) (n R : ℕ),
    H.Small n R → K.Small n R →
    ∃ G : Form d L, G.Small n R ∧ G.width = H.width + K.width ∧
      ∀ σ x, G.value σ x = H.value σ x * K.value σ x

def oiEDiagonalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (J : Chain d L) (C : Form d L) (ψ : Spatial.Field d L),
    applyChain (J ++ [.mult C]) ψ = applyChain J (fun σ x => C.value σ x * ψ σ x) ∧
    applyChain (.mult C :: J) ψ = (fun σ x => C.value σ x * applyChain J ψ σ x)

def oiERightStatement : Prop :=
  oiEProductStatement → oiEDiagonalStatement →
  ∀ (d : Dim) (L : Side) (N : Node d L) (r : Torus d L) (n v R : ℕ),
    N.OK r n v R →
    ∃ M : Node d L, M.OK r n v R ∧ ends M.chain ∧ len M.chain = len N.chain ∧
      M.width = N.width ∧ applyChain N.chain N.input.value = applyChain M.chain M.input.value

def oiECarry {d : Dim} {L : Side} (F G : Form d L) (P : Chain d L) : Prop :=
  ∀ (J : Chain d L) (ψ : Spatial.Field d L) (σ : Config d L) (x : Torus d L),
    F.value σ x * applyChain (P ++ J) ψ σ x = G.value σ x * applyChain J ψ σ x

def oiELeftStatement : Prop :=
  oiEProductStatement → oiEDiagonalStatement →
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (N : Node d L)
    (F : Form d L) (r : Torus d L) (A m n v R : ℕ),
    pinInput B N F r A m n v R → ends N.chain →
    ∃ (M : Node d L) (G : Form d L) (P : Chain d L),
      pinInput B M G r A m n v R ∧ starts M.chain ∧ ends M.chain ∧
      len P = 0 ∧ chainOK P r n R ∧ G.width = F.width + chainWidth P ∧
      N.chain = P ++ M.chain ∧ N.input = M.input ∧ oiECarry F G P

def oiERestore {d : Dim} {L : Side} (P : Chain d L) (E : Expansion d L) : Expansion d L :=
  ⟨[], E.signals.map (fun a => (a.1, ⟨P ++ a.2.chain, a.2.shift⟩)), E.correction⟩

def oiERestoreOKStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F G : Form d L) (P : Chain d L) (E : Expansion d L)
    (r : Torus d L) (m n R n' v' R' : ℕ),
    n ≤ n' → R ≤ R' → len P = 0 → chainOK P r n R →
    G.width = F.width + chainWidth P →
    (∀ a ∈ E.signals, 0 < len a.2.chain ∧ a.2.OK r m n' v' R' ∧
      G.width + chainWidth a.2.chain ≤ v') →
    ∀ a ∈ (oiERestore P E).signals, 0 < len a.2.chain ∧ a.2.OK r m n' v' R' ∧
      F.width + chainWidth a.2.chain ≤ v'

def oiERestoreEvalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F G : Form d L) (P : Chain d L) (E : Expansion d L),
    E.children = [] → oiECarry F G P →
    mass (oiERestore P E).signals = mass E.signals ∧
    ∀ p i B, (oiERestore P E).pinnedAt p i B F = E.pinnedAt p i B G

def oiTrimPin (p : Parameters) (c : ℕ) (D : ℝ) (A : ℕ) (d : Dim) (L : Side) : Prop :=
  ∀ (B : Finset (Torus d L)) (N : Node d L) (F : Form d L) (r : Torus d L)
    (m n v R : ℕ), pinInput B N F r A m n v R → starts N.chain → ends N.chain →
    let n' := enlarge c m n
    let v' := enlarge c m v
    let R' := growRadius c m R
    ∃ E : Expansion d L, E.children = [] ∧
      (∀ a ∈ E.signals, 0 < len a.2.chain ∧ a.2.OK r m n' v' R' ∧
        F.width + chainWidth a.2.chain ≤ v') ∧
      mass E.signals ≤ budget d D m ∧
      E.correction.Valid n' R' ∧ E.correction.width ≤ v' ∧
      E.correction.mass ≤ budget d D m ∧
      ∀ i, |N.pin p i B F - E.pinnedAt p i B F| ≤
        budget d D m * eta d * hMoment p d L i m

def oiEndsStatement : Prop :=
  (∀ (d : Dim) (L : Side) (N : Node d L) (r : Torus d L) (n v R : ℕ),
    N.OK r n v R →
    ∃ M : Node d L, M.OK r n v R ∧ ends M.chain ∧ len M.chain = len N.chain ∧
      ∀ p i F, N.eval p i F = M.eval p i F) ∧
  ∀ (p : Parameters) (c : ℕ) (D : ℝ) (A : ℕ) (d : Dim) (L : Side),
    1 ≤ c → oiTrimPin p c D A d L → iterPin p c D A d L

end Parisi
