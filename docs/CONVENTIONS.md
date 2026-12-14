# How to read a formalization

Start with the [guide for the paper](sources/). Look up the declaration and
read the definitions in its hypotheses and conclusion. Three choices often
change the meaning of a bound. Which messages can the parties send? How is
error normalized? Which resources does the bound count?

## One round of communication

In [`FiniteClassicalProtocol`](../NLQC/Core/Models/ClassicalCommunication/FiniteProtocol.lean#L20),
Alice and Bob share a pure state. Each applies a local instrument, then both
send their messages simultaneously. Each decoder can use both classical records
and the incoming quantum register.

- For **LOSCC**, both quantum message registers have dimension one. Only the
  classical records travel between the parties.
- With quantum messages, [`HasQuantumFootprint`](../NLQC/Core/Models/ClassicalCommunication/FiniteProtocol.lean#L52)
  bounds the product of the resource Schmidt rank and the two quantum message
  dimensions. The classical alphabet sizes do not enter this product.
- Separate models cover [mixed resources](../NLQC/Core/Models/ClassicalCommunication/FiniteMixed.lean)
  and [standard Borel records](../NLQC/Core/Models/ClassicalCommunication/StandardBorelProtocol.lean).

[Controlled tasks](../NLQC/Core/Protocols/ControlledNLQC.lean) give Alice and
Bob classical inputs $x$ and $y$. Examples include $f$-routing, $f$-BB84 and
$f$-measurement. For QPV, check the attack model as well. A
[workspace bound](../NLQC/Core/Workspace/BoundedWorkspaceStrategy.lean)
and a [commitment requirement](../NLQC/Core/Workspace/CommittedParallelStrategy.lean)
restrict different aspects of a strategy.

## Diamond error

For channels $\Phi$ and $\Psi$, the library uses the normalized distance

$$
\operatorname{diamondError}(\Phi,\Psi)=\tfrac12\|\Phi-\Psi\|_\diamond.
$$

A paper that bounds the full diamond norm by $\varepsilon$ therefore gives
`diamondError Φ Ψ ≤ ε / 2`. See
[`fullDiamondError_le_iff`](../NLQC/Core/Protocols/Conventions.lean#L19).

## Entanglement and physical qubits

A pure resource of Schmidt rank $R$ has entropy at most $\log_2 R$ bits by
[`resourceEntropy_le_logb_schmidtRank`](../NLQC/Core/Protocols/EntropyRank.lean#L118).
For example, one Bell pair has rank two, one ebit of entanglement and two
physical qubits, one in each laboratory.

[`HasApproxLOSCCPhys`](../NLQC/Core/Protocols/PhysicalQubits.lean#L67) bounds
the two resource register sizes separately and imposes an entropy budget.
[`HasApproxLOSCCPhysQ`](../NLQC/Core/Protocols/PhysicalQubits.lean#L79)
bounds the total number of physical resource qubits across both laboratories.

## Statements, proofs and axiom checks

A definition of type `Prop` states a claim. Look for a theorem proving it and
check whether the proof requires additional assumptions. The
[worked example](../README.md#use-a-theorem-in-lean) shows how to inspect both.

`lake build NLQC NLQCTests` compiles the library and its tests. The
[`#audit` command](../NLQCTests/AuditCommand.lean) fails if a named declaration
depends on axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
A plain `#print axioms` reports dependencies. Some tests use `#guard_msgs`
to check that report. These tests cover selected declarations.

## Certificates

Sometimes finding a witness is much harder than verifying it. In the
[measurement classification](sources/PauwelsLocalization.md), Lean checks
finite case reductions. For the [six-state game](sources/EscolaFarrasSpeelmanConstrained.md),
Lean checks matrix identities and positivity bounds. The library includes
the data for both proofs. Repeating the original searches is unnecessary.

The [corrections guide](ERRATA_AND_IMPROVEMENTS.md) distinguishes formal
counterexamples from observations about a paper's argument.
