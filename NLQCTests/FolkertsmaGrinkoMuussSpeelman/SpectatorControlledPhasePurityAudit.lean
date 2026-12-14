module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Invariants.SpectatorControlledPhasePurity

@[expose] public section

set_option pp.deepTerms true
set_option pp.maxSteps 1000000

/-! Full statements and axioms of the source spectator purity formula. -/

set_option pp.universes true in
#check @NLQC.realign_gram_sq_trace_diagonal
/-- info: 'NLQC.realign_gram_sq_trace_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.realign_gram_sq_trace_diagonal

set_option pp.universes true in
#check @NLQC.realign_gram_sq_trace_diagonal_spectators
/-- info: 'NLQC.realign_gram_sq_trace_diagonal_spectators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.realign_gram_sq_trace_diagonal_spectators

set_option pp.universes true in
#check @NLQC.purity_spectatorControlledPhase_scale
/-- info: 'NLQC.purity_spectatorControlledPhase_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purity_spectatorControlledPhase_scale

set_option pp.universes true in
#check @NLQC.purity_spectatorControlledPhase
/-- info: 'NLQC.purity_spectatorControlledPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purity_spectatorControlledPhase

set_option pp.universes true in
#check @NLQC.purity_bitstringControlledPhase
/-- info: 'NLQC.purity_bitstringControlledPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purity_bitstringControlledPhase
