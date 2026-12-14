module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Invariants.PurityReindex

@[expose] public section

/-! Full statements and axioms of finite local basis invariance. -/

set_option pp.deepTerms true

set_option pp.universes true in
#check @NLQC.trace_submatrix_equiv
#print axioms NLQC.trace_submatrix_equiv

set_option pp.universes true in
#check @NLQC.realign_submatrix_prodCongr
#print axioms NLQC.realign_submatrix_prodCongr

set_option pp.universes true in
#check @NLQC.purity_reindex_equiv
/-- info: 'NLQC.purity_reindex_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purity_reindex_equiv
