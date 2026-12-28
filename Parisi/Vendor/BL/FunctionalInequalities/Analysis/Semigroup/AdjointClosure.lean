-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Analysis.Semigroup.AdjointComp
public import Mathlib.Topology.Algebra.Module.LinearPMap

@[expose] public section

noncomputable section

open scoped LinearPMap RealInnerProductSpace

namespace FunctionalInequalities.Analysis.Semigroup

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

theorem apply_sub_of_eq_sub {S : H₀ →ₗ.[ℝ] H₁} {x y z : H₀} (hx : x ∈ S.domain)
    (hy : y ∈ S.domain) (hz : z ∈ S.domain) (h : z = x - y) :
    S ⟨z, hz⟩ = S ⟨x, hx⟩ - S ⟨y, hy⟩ := by
  subst h
  exact S.map_sub ⟨x, hx⟩ ⟨y, hy⟩

theorem exists_mem_domain_apply_eq_of_tendsto {S : H₀ →ₗ.[ℝ] H₁} (hS : S.IsClosed)
    {x : ℕ → H₀} (hx : ∀ n, x n ∈ S.domain) {a : H₀} {b : H₁}
    (hxa : Filter.Tendsto x Filter.atTop (nhds a))
    (hSb : Filter.Tendsto (fun n => S ⟨x n, hx n⟩) Filter.atTop (nhds b)) :
    ∃ h : a ∈ S.domain, S ⟨a, h⟩ = b := by
  have hgraph : (a, b) ∈ S.graph :=
    hS.mem_of_tendsto (hxa.prodMk_nhds hSb)
      (Filter.Eventually.of_forall fun n => S.mem_graph ⟨x n, hx n⟩)
  obtain ⟨y, hy1, hy2⟩ := S.mem_graph_iff.mp hgraph
  have hy1' : (y : H₀) = a := hy1
  have hy2' : S y = b := hy2
  have hmem : a ∈ S.domain := by rw [← hy1']; exact y.2
  refine ⟨hmem, ?_⟩
  rw [show (⟨a, hmem⟩ : S.domain) = y from Subtype.ext hy1'.symm]
  exact hy2'

theorem inner_eq_inner_closure_apply {T : H₀ →ₗ.[ℝ] H₁} (hT : T.IsClosable) {w : H₀} {v : H₁}
    (h : ∀ x : T.domain, ⟪w, (x : H₀)⟫ = ⟪v, T x⟫) (x : T.closure.domain) :
    ⟪w, (x : H₀)⟫ = ⟪v, T.closure x⟫ := by
  have hmem : ((x : H₀), T.closure x) ∈ T.graph.topologicalClosure := by
    rw [hT.graph_closure_eq_closure_graph]
    exact T.closure.mem_graph x
  have hclosed : IsClosed {p : H₀ × H₁ | ⟪w, p.1⟫ = ⟪v, p.2⟫} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  have hsub : (T.graph : Set (H₀ × H₁)) ⊆ {p : H₀ × H₁ | ⟪w, p.1⟫ = ⟪v, p.2⟫} := by
    intro p hp
    obtain ⟨y, rfl⟩ := T.mem_graph_iff'.mp hp
    exact h y
  have hcl := closure_minimal hsub hclosed
  rw [← Submodule.topologicalClosure_coe] at hcl
  exact hcl hmem

variable [CompleteSpace H₀]

theorem mem_adjoint_domain_closure_of_forall {T : H₀ →ₗ.[ℝ] H₁} (hT : T.IsClosable) {w : H₀}
    {v : H₁} (h : ∀ x : T.domain, ⟪w, (x : H₀)⟫ = ⟪v, T x⟫) : v ∈ T.closure†.domain :=
  LinearPMap.mem_adjoint_domain_of_exists v ⟨w, inner_eq_inner_closure_apply hT h⟩

theorem adjoint_closure_apply_eq_of_forall {T : H₀ →ₗ.[ℝ] H₁} (hT : T.IsClosable)
    (hd : Dense (T.closure.domain : Set H₀)) {w : H₀} {v : H₁}
    (h : ∀ x : T.domain, ⟪w, (x : H₀)⟫ = ⟪v, T x⟫) :
    T.closure† ⟨v, mem_adjoint_domain_closure_of_forall hT h⟩ = w :=
  LinearPMap.adjoint_apply_eq hd _ (inner_eq_inner_closure_apply hT h)

end FunctionalInequalities.Analysis.Semigroup
