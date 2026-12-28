module
public import Parisi.CascadeMarking.Statements.Ratio

namespace Parisi.CascadeMarking.Proofs

private lemma cascadeExponents_of_valid {r : ℕ} {b : ℕ → ℝ}
    (hb : Parisi.Cascade.ValidLevels (Parisi.CascadeMarking.cut r b)) :
    OAI.IsingPerceptron.CascadeExponents r b := by
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · exact hb.2 ⟨i, hi⟩
  · have hi : i < r := lt_trans hij hj
    exact hb.1 (show (⟨i, hi⟩ : Fin r) < ⟨j, hj⟩ from hij)

public theorem NoiseLog : Parisi.CascadeMarking.NoiseLogStatement := by
  intro r T _ _ b μ X hb ready s
  rcases ready with ⟨_, hu, hc, hm, hroot, _⟩
  have h := OAI.IsingPerceptron.noiseCascade_log_integral r b
    (cascadeExponents_of_valid hb) μ (X := Parisi.CascadeMarking.value r b μ X)
    (c := Parisi.CascadeMarking.increment r b μ X) (u := Parisi.CascadeMarking.writeMark r)
    hc hu (fun _ _ _ => rfl) hm s
  exact ⟨h.2.1, h.2.2.1.trans (hroot s)⟩

end Parisi.CascadeMarking.Proofs
