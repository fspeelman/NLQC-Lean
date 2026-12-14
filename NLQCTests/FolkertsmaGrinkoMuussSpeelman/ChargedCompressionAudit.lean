module

public import NLQC.Core.Models.ForwardCompression
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.PVMQualitativeGap

@[expose] public section

/-!
# Support-charge preservation audit
-/

set_option pp.deepTerms true
set_option format.width 120

namespace NLQCTests

open NLQC

#check @PureProtocol.exists_bounded_support_charged_fin_representative
#check @PureProtocol.exists_bounded_support_charged_fin_pvm_representative

/-- info: 'NLQC.PureProtocol.exists_bounded_support_charged_fin_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PureProtocol.exists_bounded_support_charged_fin_representative

/-- info: 'NLQC.PureProtocol.exists_bounded_support_charged_fin_pvm_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PureProtocol.exists_bounded_support_charged_fin_pvm_representative

end NLQCTests
