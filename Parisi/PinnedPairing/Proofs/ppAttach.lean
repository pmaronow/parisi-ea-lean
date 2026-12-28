module
public import Parisi.PinnedPairing.Statements.Nodes

namespace Parisi.PinnedPairing.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private noncomputable def ppTiltAtom (n k : ℕ) (B : Finset (Torus d L)) (a : Atom d L) :
    Atom d L :=
  ⟨a.scalar, a.offsets ∪ B, fun σ => hits n k B σ * a.test σ⟩

private noncomputable def ppTiltForm (n k : ℕ) (B : Finset (Torus d L)) (F : Form d L) : Form d L :=
  ⟨F.width + B.card, F.atoms.map (ppTiltAtom n k B)⟩

private lemma atSites_mono {n m : ℕ} {Z : Finset (Torus d L)} {F : Test d L}
    (h : n ≤ m) (hF : AtSites n Z F) : AtSites m Z F := by
  intro σ τ hστ
  exact hF σ τ (fun i hi x hx => hστ i (lt_of_lt_of_le hi h) x hx)

private lemma atSites_mul {n : ℕ} {Z W : Finset (Torus d L)} {F G : Test d L}
    (hF : AtSites n Z F) (hG : AtSites n W G) :
    AtSites n (W ∪ Z) (fun σ => F σ * G σ) := by
  intro σ τ hστ
  have h1 : F σ = F τ := hF σ τ (fun i hi x hx => hστ i hi x (Finset.mem_union_right W hx))
  have h2 : G σ = G τ := hG σ τ (fun i hi x hx => hστ i hi x (Finset.mem_union_left Z hx))
  show F σ * G σ = F τ * G τ
  rw [h1, h2]

private lemma unitTest_mul {F G : Test d L} (hF : UnitTest F) (hG : UnitTest G) :
    UnitTest (fun σ => F σ * G σ) := by
  intro σ
  show |F σ * G σ| ≤ 1
  rw [abs_mul]
  have h := mul_le_mul (hF σ) (hG σ) (abs_nonneg _) zero_le_one
  rwa [one_mul] at h

private lemma valid_tilt {n R : ℕ} (k : ℕ) (B : Finset (Torus d L)) (F : Form d L)
    (hF : F.Valid n R) (hB : nearPins B) (hU : UnitTest (hits n k B))
    (hA : AtSites (n+k) B (hits n k B)) :
    (ppTiltForm n k B F).Valid (n+k) (R+3) := by
  intro a ha
  have ha' : a ∈ F.atoms.map (ppTiltAtom n k B) := ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha'
  obtain ⟨hbU, hbA, hbc, hbr⟩ := hF b hb
  refine ⟨unitTest_mul hU hbU, atSites_mul hA (atSites_mono (Nat.le_add_right n k) hbA), ?_, ?_⟩
  · show (b.offsets ∪ B).card ≤ F.width + B.card
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add hbc le_rfl)
  · intro x hx
    have hx' : x ∈ b.offsets ∪ B := hx
    rcases Finset.mem_union.1 hx' with h | h
    · have := hbr x h
      omega
    · have := hB x h
      omega

private lemma mass_tilt (n k : ℕ) (B : Finset (Torus d L)) (F : Form d L) :
    (ppTiltForm n k B F).mass = F.mass := by
  show ((F.atoms.map (ppTiltAtom n k B)).map (fun a => |a.scalar|)).sum =
    (F.atoms.map (fun a => |a.scalar|)).sum
  simp [List.map_map, Function.comp_def, ppTiltAtom]

private lemma value_tilt (h : ℝ) (τ : Config d L) :
    ∀ atoms : List (Atom d L),
      (atoms.map (fun a => a.scalar * (h * a.test τ))).sum =
        h * (atoms.map (fun a => a.scalar * a.test τ)).sum
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.sum_cons, value_tilt h τ as]
    ring

public theorem ppAttach : Parisi.ppAttachStatement := by
  unfold Parisi.ppAttachStatement
  intro d L F B n k R hF hB hU hA
  refine ⟨ppTiltForm n k B F, And.intro (valid_tilt k B F (And.left hF) hB hU hA) ?_, ?_, ?_⟩
  · rw [mass_tilt]
    exact And.right hF
  · exact le_rfl
  · funext σ x
    show ((F.atoms.map (ppTiltAtom n k B)).map (fun a => a.scalar * a.test (move σ x))).sum =
      hits n k B (move σ x) * (F.atoms.map (fun a => a.scalar * a.test (move σ x))).sum
    simp only [List.map_map]
    exact value_tilt (hits n k B (move σ x)) (move σ x) F.atoms

end Parisi.PinnedPairing.Proofs
