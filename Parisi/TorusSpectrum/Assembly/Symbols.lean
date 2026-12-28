module
public import Parisi.TorusSpectrum.Statements.Symbols

public section
noncomputable section
namespace Parisi
open Spatial

theorem TSHighKernel_of_pair (waves : TSWaveStatement) (even : TSNegLamStatement)
    (pair : TSPairStatement) : TSHighKernelStatement := by
  intro d L x y
  have h := Complex.conj_eq_iff_re.mp (pair waves even d L (x - y))
  rw [Complex.re_sum] at h
  rw [high, Complex.ofReal_div, h, Complex.ofReal_natCast]

theorem TSHighSymbol_of_kernel (kernel : TSHighKernelStatement) (waves : TSWaveStatement)
    (expand : TSHighExpansionStatement) (syn : TSSynthesisStatement) : TSHighSymbolStatement := by
  intro d L v k
  apply congrFun (syn d L (act (high d L) v)
    (fun j => if j ∈ highModes d L then ft v j else 0) ?_) k
  intro x
  rw [expand kernel waves d L v x]
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem_eq]

theorem TSLowSymbol_of_high (lo : TSLowActionStatement) (sub : TSFtSubStatement)
    (hi : TSHighSymbolStatement) : TSLowSymbolStatement := by
  intro d L v k
  rw [lo, sub, hi d L v k]
  by_cases hk : k ∈ highModes d L <;> simp [hk]

theorem TSAtZero_of_wave (waves : TSWaveStatement) : TSAtZeroStatement := by
  intro d L v
  have hw (z : Torus d L) : wave 0 z = 1 := (waves d L z).2.1
  simp only [ft, hw, mul_one, mean, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem TSZeroHigh_of_lam (bounds : TSLamStatement) : TSZeroHighStatement := by
  intro d L h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [(bounds d L).1, abs_one]
  exact h.trans (half_lt_self zero_lt_one)

theorem TSCenterSymbol_of_high (hi : TSHighSymbolStatement) (center : TSCenterActionStatement)
    (sub : TSFtSubStatement) (atZero : TSAtZeroStatement) (const : TSConstantStatement)
    (syn : TSSynthesisStatement) (waves : TSWaveStatement) : TSCenterSymbolStatement := by
  intro d L h0 v k
  rw [center, sub, hi d L v k, const syn waves]
  by_cases hk : k = 0
  · subst k
    simp [h0, atZero d L v]
  · simp [Finset.mem_erase, hk]

theorem TSInjective_of_inversion (inv : TSInversionStatement) : TSInjectiveStatement := by
  intro d L v w h
  funext x
  apply Complex.ofReal_injective
  rw [inv d L v, inv d L w, h]

theorem TSCenterRows_of_symbol (inj : TSInjectiveStatement) (mask : TSCenterSymbolStatement)
    (const : TSConstantStatement) (syn : TSSynthesisStatement) (waves : TSWaveStatement) :
    TSCenterRowsStatement := by
  intro d L h0 x
  have hv : act (centered d L) (fun _ => 1) = (fun _ => 0) := by
    apply inj d L
    funext k
    rw [mask d L h0, const syn waves, const syn waves]
    by_cases hk : k = 0 <;> simp [hk]
  simpa only [act, mul_one] using congrFun hv x

theorem TSDiagonal_of_wave (waves : TSWaveStatement) : TSDiagonalStatement := by
  intro d L x
  have hw (k : Torus d L) : wave k 0 = 1 := (waves d L k).1
  simp only [high, sub_self, hw, Complex.one_re, Finset.sum_const,
    nsmul_eq_mul, mul_one, rho]

theorem TSSymbols_of_fourier (fourier : TSFourierStatement) (pair : TSPairStatement)
    (expand : TSHighExpansionStatement) (lo : TSLowActionStatement)
    (center : TSCenterActionStatement) (const : TSConstantStatement)
    (spatial : TSHighSpatialStatement) (others : TSOtherSpatialStatement) :
    TSSymbolsStatement := by
  obtain ⟨waves, inv, syn, _, sub, even, bounds, _, _⟩ := fourier
  have hi := TSHighSymbol_of_kernel (TSHighKernel_of_pair waves even pair) waves expand syn
  have cen := TSCenterSymbol_of_high hi center sub (TSAtZero_of_wave waves) const syn waves
  have inj := TSInjective_of_inversion inv
  exact ⟨inj, hi, TSLowSymbol_of_high lo sub hi, cen, TSZeroHigh_of_lam bounds,
    TSDiagonal_of_wave waves, TSCenterRows_of_symbol inj cen const syn waves,
    fun d L => ⟨spatial waves d L, others d L (spatial waves d L)⟩⟩

end Parisi
