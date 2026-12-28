module
public import Parisi.DiracTests.Assembly.Entry
public import Parisi.DiracTests.Assembly.Limits
public import Parisi.Packages.Interface

public section
namespace Parisi

theorem diracTestsPackage_of_leaves
    (hrelabel : DiracRelabelStatement) (hatom : DiracAtomStatement)
    (hrepeat : DiracRepeatStatement) (hsample : DiracSampleStatement) :
    Contracts.DiracTestsPackageStatement := by
  intro hw hr
  have he := diracEntry_of_marginal_atom (diracMarginal_of_relabel hrelabel) hatom
  have ht := diracTuple_of_entry_repeat he hrepeat
  have hg := diracRegular_of_sample hsample hw hr
  exact diracTests_of_window_local
    (diracWindow_of_tuple_regular ht hg) (diracLocal_of_entry_regular he hg)

end Parisi
