module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial Parisi.ColumnSwap

private theorem push_mid_eq {d : Dim} {L : Side} (f : Factor d L) (c : Cut d L) :
    (Cut.push f c).mid = c.mid := rfl

private theorem cuts_width_sum {d : Dim} {L : Side} (J : Chain d L) :
    ((cuts J).map fun c => c.mid.width).sum = chainWidth J := by
  induction J with
  | nil => simp [cuts, chainWidth]
  | cons f J ih =>
    cases f with
    | conv a =>
      have hmap : ((cuts J).map (Cut.push (.conv a))).map (fun c => c.mid.width)
          = (cuts J).map (fun c => c.mid.width) := by
        rw [List.map_map]
        rfl
      show (((cuts J).map (Cut.push (.conv a))).map fun c => c.mid.width).sum
          = chainWidth (Factor.conv a :: J)
      rw [hmap, ih]
      simp [chainWidth, factorWidth]
    | mult C =>
      have hmap : ((cuts J).map (Cut.push (.mult C))).map (fun c => c.mid.width)
          = (cuts J).map (fun c => c.mid.width) := by
        rw [List.map_map]
        rfl
      show ((Cut.mk [] C J :: (cuts J).map (Cut.push (.mult C))).map
          fun c => c.mid.width).sum = chainWidth (Factor.mult C :: J)
      rw [List.map_cons, List.sum_cons, hmap, ih]
      simp [chainWidth, factorWidth]

private theorem cuts_factor {d : Dim} {L : Side} (J : Chain d L) :
    ∀ c ∈ cuts J, J = c.left ++ (Factor.mult c.mid :: c.right) := by
  induction J with
  | nil =>
    intro c hc
    simp [cuts] at hc
  | cons f J ih =>
    cases f with
    | conv a =>
      intro c hc
      have hc' : c ∈ (cuts J).map (Cut.push (.conv a)) := by
        simpa [cuts] using hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
      have h0 := ih c0 hc0
      show Factor.conv a :: J = (Factor.conv a :: c0.left) ++ (Factor.mult c0.mid :: c0.right)
      rw [h0]
      rfl
    | mult C =>
      intro c hc
      have hc' : c ∈ Cut.mk [] C J :: (cuts J).map (Cut.push (.mult C)) := by
        simpa [cuts] using hc
      rcases List.mem_cons.mp hc' with rfl | hc''
      · rfl
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc''
        have h0 := ih c0 hc0
        show Factor.mult C :: J = (Factor.mult C :: c0.left) ++ (Factor.mult c0.mid :: c0.right)
        rw [h0]
        rfl

public theorem csCutWidths : Parisi.csCutWidthsStatement := by
  unfold Parisi.csCutWidthsStatement
  intro d L J
  exact ⟨cuts_width_sum J, cuts_factor J⟩

end Parisi.ColumnSwap.Proofs
