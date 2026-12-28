module
public import Parisi.LocalChain.Statements.Rows

namespace Parisi.LocalChain.Proofs

private theorem identity_reflect {d : Parisi.Dim} {L : Parisi.Side}
    (x y a : Parisi.Torus d L) :
    Parisi.Spatial.identity d L (a - x) (a - y) = Parisi.Spatial.identity d L x y := by
  unfold Parisi.Spatial.identity
  simp only [sub_right_inj]

private theorem rowSign_of_reflect {d : Parisi.Dim} {L : Parisi.Side}
    (hK : ∀ x y a : Parisi.Torus d L, Parisi.torusK d L (a - x) (a - y) = Parisi.torusK d L x y)
    (s z : Parisi.Torus d L) :
    Parisi.lcRowCoeff s (s - z) = -Parisi.lcRowCoeff s z := by
  have k1 : Parisi.torusK d L 0 (s - z) = Parisi.torusK d L s z := by
    have h := hK s z s
    rwa [sub_self] at h
  have k2 : Parisi.torusK d L s (s - z) = Parisi.torusK d L 0 z := by
    have h := hK 0 z s
    rwa [sub_zero] at h
  have i1 : Parisi.Spatial.identity d L 0 (s - z) = Parisi.Spatial.identity d L s z := by
    have h := identity_reflect s z s
    rwa [sub_self] at h
  have i2 : Parisi.Spatial.identity d L s (s - z) = Parisi.Spatial.identity d L 0 z := by
    have h := identity_reflect 0 z s
    rwa [sub_zero] at h
  simp only [Parisi.lcRowCoeff]
  rw [k1, k2, i1, i2]
  ring

public theorem LCRowSign : Parisi.LCRowSignStatement := by
  unfold Parisi.LCRowSignStatement
  intro hk d L s z
  unfold Parisi.LCKernelStatement at hk
  obtain ⟨_, _, hrefl⟩ := hk (d := d) (L := L)
  exact rowSign_of_reflect hrefl s z

end Parisi.LocalChain.Proofs

public theorem Parisi.LCRowSign : Parisi.LCRowSignStatement :=
  Parisi.LocalChain.Proofs.LCRowSign
