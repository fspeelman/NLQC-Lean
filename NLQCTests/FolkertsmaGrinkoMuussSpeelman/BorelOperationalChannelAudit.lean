module

public import NLQC.Core.Models.ClassicalCommunication.BorelOperationalChannel

@[expose] public section

/-! # Whole operational integrals independent of RN versions -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.integrable_jointDensityChannel

/-- info: 'NLQC.ClassicalCommunication.integrable_jointDensityChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.integrable_jointDensityChannel

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.CPVectorInstrument.reconstructed_density_ae_eq

/-- info: 'NLQC.ClassicalCommunication.CPVectorInstrument.reconstructed_density_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.CPVectorInstrument.reconstructed_density_ae_eq

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.integrable_operationDensity

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.integrable_operationDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.integrable_operationDensity

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.score_operationalChannel

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.score_operationalChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.score_operationalChannel

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.linearScore_operationalChannel

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.linearScore_operationalChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.linearScore_operationalChannel

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationalChannel_eq_of_reconstructed_densities

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationalChannel_eq_of_reconstructed_densities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationalChannel_eq_of_reconstructed_densities
