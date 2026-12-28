module

public import Parisi.Bands.Assembly.Slack
public import Parisi.Bands.Assembly.Spaces
public import Parisi.Bands.Assembly.Transfer
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem bandsPackage_of_slack_transfer (hs : BandsSlackStatement)
    (ht : BandsTransferStatement) : BandsPackageStatement := by
  intro hw hr ν Q hQ r I hI δ hδ
  obtain ⟨c, hc, ho, hm, hb⟩ :=
    hs hw ν Q hQ I (fun j => ⟨(hI j).1, (hI j).2.2⟩) δ hδ
  refine ⟨c, hc, ?_⟩
  intro S _ P k A hq i
  exact (ht hw hr Q (bandsEvent I c) ho hm (1 - δ) hb S P k A hq i).2

theorem bandsPackage_of_leaves (hs : BandsSignedOpenStatement) (hp : BandsSupportMassStatement)
    (he : BandsExhaustionStatement) (hl : BandsFullLimitStatement)
    (hf : BandsSampleMapsStatement) (hm : BandsMapTestStatement)
    (hc : BandsCylinderStatement) : BandsPackageStatement :=
  bandsPackage_of_slack_transfer (bandsSlack_of_leaves hs hp he hl)
    (bandsTransfer_of_maps (bandsTupleSpace_of_nested bandsNested_of_weakLaws) hf hm hc)

end Parisi
