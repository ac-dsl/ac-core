# The categorical core of Abstract Cryptography

*A literate account of `ac-core`.*

This document states the security model of the AC DSL: what a system is, when two systems are
equal, and what it means for a protocol to construct one resource from another. Every definition
and theorem below is **spliced verbatim from the Lean sources** by `scripts/literate.py`, at the
source range Lean records for it. Proofs are elided (`⋯`) unless shown. A renamed or deleted
declaration breaks the generator, and `scripts/literate.py --check` fails when this file is stale.

Everything here is checked by Lean against Mathlib and depends only on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

**Plan.**

| § | Content |
|---|---|
| 0 | The model `C` in which systems compute |
| 1 | Interfaces and finite programs |
| 2 | Resources, converters, simulations |
| 3 | The system category `Sys(C)`: equality is indistinguishability |
| 4 | `coPara`: the bicategory where the adversary lives |
| 5 | Security and availability, and how constructions compose |
| 6 | Restricted distinguishers |
| 7 | Parties and local protocols |
| 8 | Adaptive corruption |
| 9 | What is not in the core |

**Notation.**
- `⊗`, `𝟙`, `α`, `λ`, `ρ` and `β` are the tensor, unit, associator, unitors and braiding of a
  symmetric monoidal category.
- `f ≫ g` is diagrammatic composition, also written `f ; g`.
- `X ◁ g` and `f ▷ Y` are whiskerings.
- `⊕ᵢ` is the side-by-side sum of interfaces and `∅` the empty interface.

---

## §0 The model

Systems compute in a symmetric monoidal category `C`, the **model**: Markov kernels for
classical systems, CPTP maps for quantum ones. The core asks three things of it.

**Discarding.** The unit is terminal, so a run can discard a system's state when it is over.

{{full AC.Affine}}

**Registers.** A register is classical data held in `C`, which programs can branch on. `case` is
deliberately *not* a coproduct: quantumly it is a measurement.

{{full AC.Register}}

**Acceptance.** A verdict held in a `Bool` register is accepted with some probability.

{{full AC.Accept}}

{{full AC.Model}}

---

## §1 Interfaces and programs

An interface is a set of ports, each with a question object and an answer object of `C`.

{{full AC.Interface}}

{{full AC.Interface.sum}}

{{full AC.Interface.empty}}

A program over `P` is a finite tree. It applies morphisms of `C`, asks questions at the ports of
`P`, and branches on registers.

{{full AC.Prog}}

---

## §2 Resources, converters, simulations

A **resource** is a Mealy machine internal to `C`. Its state is an object of `C`, threaded
linearly, so it may be quantum memory.

{{full AC.Resource}}

{{full AC.run}}

A **converter** is a Mealy machine whose steps are programs over another interface. Converters
stack, and a resource is the same thing as a converter out of `∅`.

{{full AC.Converter}}

{{full AC.Converter.id}}

{{full AC.Converter.comp}}

{{full AC.Converter.toRes}}

A **simulation** is a state map that commutes with preparation and with every answer. It is the
core's only proof principle: everything that is equal in §3 is equal because of a simulation.

{{full AC.Converter.Hom}}

**Side by side.** `α ▷ P'` runs `α` on the left half and passes the right half through, and
`Q ◁ β` does the converse.

{{full AC.Converter.parL}}

{{full AC.Converter.parR}}

{{full AC.Converter.par}}

**Relays.** A relabelling of ports gives a stateless converter that only forwards questions. The
associator, unitors and braiding of `⊕ᵢ` are relays.

{{full AC.Relabel}}

{{full AC.Converter.relay}}

In a concrete proof, a simulation is checked step by step, so a composite's step has to be
computed. The tactic `ac_unfold` (`AC/Unfold.lean`) does this: it rewrites a step of a stack of
`attach`es, `comp`s, `par`s, relays, pairs and local protocols into a composite of morphisms of `C`,
for the model's own normal form to finish.

---

## §3 The system category

### Observation

A **distinguisher** on `P` is a converter `P ⟶ 𝕍` into the verdict interface. A closed system
`∅ ⟶ 𝕍` is **observed** by preparing it, asking its single question, and reading the verdict.

{{full AC.Interface.verdict}}

{{full AC.obs}}

{{full AC.dist}}

{{stmt AC.dist_le_one}}

{{stmt AC.dist_triangle}}

Absorbing a converter into the distinguisher is exact:

{{stmt AC.dist_reindex}}

### Equality of systems

Two converters are **equal** when no closed context can tell them apart. A context is a resource
below, a distinguisher above, and a side interface `X` beside the hole.

{{full AC.Converter.Equiv}}

{{stmt AC.Converter.Hom.equiv}}

For resources, a side interface adds nothing, so equality *is* indistinguishability:

{{stmt AC.resource_equiv_iff}}

A simulation commutes from *every* state, reachable or not, so two resources that agree on the
states a run reaches may have none: a simulator that draws lazily holds states no run of the other
side matches. A **simulation up to an invariant** commutes only from normal states, those a
normaliser `I` fixes. Normalising is a morphism of `C`, so the notion is model-generic, and in a
Kleisli model `I` may draw. It is still the core's one principle: it is two simulations, through
the resource that normalises before every step.

{{full AC.Resource.HomOn}}

{{stmt AC.Resource.HomOn.obs_eq}}

### `Sys(C)` is a symmetric monoidal category

Morphisms are kept raw: converters themselves, with equality `≈`. The categorical laws therefore
hold up to `≈`, which is the definition of a symmetric monoidal category **enriched in setoids**.

{{full AC.SetoidCat}}

{{full AC.SetoidSMC}}

> **Theorem 3.1.** Interfaces and converters form a setoid-enriched symmetric monoidal category,
> with tensor `⊕ᵢ`, unit `∅`, whiskerings `▷`/`◁` and relays as structural isomorphisms.

{{stmt AC.Sys}}

Quotienting by `≈` gives a symmetric monoidal category in Mathlib's sense. That is the setting
from §4 on, where only equations between systems matter. Below `Sys(C)`, where things are run,
representatives stay raw.

{{full AC.SetoidSMC.Q}}

{{stmt AC.SetoidSMC.Q.instMonoidalCategory}}

{{stmt AC.SetoidSMC.Q.instSymmetricCategory}}

{{full AC.SysQ}}

Every equation between systems from here on is proved in `SysQ C`: both sides are sent to the
quotient (`Converter.q`), where stacking is composition, `‖` is the tensor, relays are the structural
isomorphisms, and Mathlib's monoidal lemmas do the bookkeeping. Distances only see classes:

{{stmt AC.dist_q}}

`SysQ C` is **observational**: it has a verdict object, and probabilities of acceptance.

{{full AC.Observational}}

{{full AC.Observational.dist}}

{{full AC.Observational.Separated}}

> **Theorem 3.2.** In `SysQ C`, distinguishers separate states.

{{stmt AC.instSeparatedSysQ}}

---

## §4 coPara: where the adversary lives

An adversary is not a party to a protocol. They are an extra output of every resource: the
coparameter of a 1-cell in `coPara`.

**Definition 4.1 (admissible morphisms).** Admissible morphisms are the allowed 2-cells, i.e. the
allowed simulators: all of them, or for instance the efficient ones. They must form a wide monoidal
subcategory.

{{full AC.Admissible}}

**Definition 4.2 (coPara).** Fix a symmetric monoidal category `𝒞` and admissible morphisms `S`.
`coPara_S(𝒞)` has
- **0-cells:** the objects of `𝒞`;
- **1-cells `X ⟶ Y`:** pairs `(M, f : X ⟶ Y ⊗ M)`, where `M` is the coparameter;
- **2-cells `(M, f) ⟶ (M', f')`:** admissible `r : M ⟶ M'` with `f ≫ (Y ◁ r) = f'`.

This is the dual of the construction `C(x: jΣ)` of Hermida–Tennent (*Monoidal indeterminates and
categories of possible worlds*, ENTCS 249, 2009, §2.2), with `Σ` the wide subcategory `S`. Unlike
Para's parameter, the coparameter is visible: a distinguisher sees it.

{{full AC.CoPara}}

{{full AC.CoPara.Hom}}

{{full AC.CoPara.Cell}}

The identity 1-cell carries no coparameter. Composition accumulates the coparameters:

{{full AC.CoPara.id}}

{{full AC.CoPara.comp}}

{{full AC.CoPara.whiskerLeft}}

{{full AC.CoPara.whiskerRight}}

> **Theorem 4.3.** `coPara_S(𝒞)` is a bicategory. Its structural 2-cells are the structural
> isomorphisms of `𝒞` acting on the coparameters, and its coherence laws are those of `𝒞`.

{{stmt AC.CoPara.instBicategory}}

**The embedding of `𝒞`.** A morphism is a 1-cell with no coparameter. Composing a 1-cell with an
embedded morphism is acting on its output, up to an invertible 2-cell:

{{full AC.CoPara.ofHom}}

{{full AC.CoPara.Hom.postcomp}}

{{stmt AC.CoPara.compOfHomIso}}

{{full AC.CoPara.Hom.reparam}}

**Blocking.** This is the well-definedness argument of Hermida–Tennent's universal property
(their Thm 2.7), dualised. A family of maps out of the coparameters that is natural along a 2-cell
cannot tell the source of the 2-cell from its target. §5 uses it as "a simulator that commutes
with blocking turns security into availability".

{{stmt AC.CoPara.Cell.block}}

**ε-2-cells.** In an observational category, a 2-cell can hold up to an error that depends on the
distinguisher:

{{full AC.CoPara.ApproxCell}}

{{stmt AC.CoPara.Cell.approx}}

{{stmt AC.CoPara.ApproxCell.cell}}

---

## §5 Security and availability

**The data of a construction statement.**

| name | kind | role |
|---|---|---|
| `HR`, `ER` | interfaces | honest and adversarial interfaces of the **assumed** resource |
| `HF`, `EF` | interfaces | honest and adversarial interfaces of the **constructed** resource |
| `R : ∅ ⟶ HR ⊕ᵢ ER` | morphism of `Sys(C)` | the assumed resource; the 1-cell `R̄ = (ER, R) : ∅ ⟶ HR` |
| `F : ∅ ⟶ HF ⊕ᵢ EF` | morphism of `Sys(C)` | the constructed resource; the 1-cell `F̄ = (EF, F)` |
| `π : HR ⟶ HF` | morphism of `Sys(C)` | the protocol, on the honest ports only |
| `σ : EF ⟶ ER` | morphism of `Sys(C)` | the simulator |
| `Z` | interface | "nobody attacks" |
| `βR : ER ⟶ Z`, `βF : EF ⟶ Z` | morphisms of `Sys(C)` | blocking converters, part of the specification |
| `𝒟 : Set (Distinguisher _)` | set | the distinguishers the claim is made against |
| `ε : Err _` | function | the error, as a function of the distinguisher |

Errors are functions of the distinguisher rather than numbers. A computational step's error is
the advantage of an explicit reduction built from `D`.

{{full AC.Distinguisher}}

{{full AC.Err}}

{{full AC.Resource.bar}}

### Definitions

These are stated on raw converters, against a class of distinguishers (§6). Against all of them,
a construction is `Constructs`.

{{full AC.Secure}}

{{full AC.Available}}

{{full AC.ConstructsAgainst}}

{{full AC.Constructs}}

### What they mean

> **Theorem 5.1 (security is an ε-2-cell).** `σ` is ε-secure iff it is an ε-2-cell of
> `coPara_S(SysQ C)` from the ideal world `F̄` to the real world, `R̄` acted on by `π`.

{{stmt AC.secure_iff_approxCell}}

> **Theorem 5.2 (perfect security is a 2-cell).** There is a perfectly secure admissible simulator
> iff there is a 2-cell `F̄ ⟶ R̄ ≫ π̂` in `coPara_S(SysQ C)`. Here `R̄ ≫ π̂` is the composite of
> the resource and the embedded protocol.

{{stmt AC.Secure.cell}}

{{stmt AC.perfectlySecure_iff_cell}}

> **Theorem 5.3 (availability).** Availability says the identity of `Z` is an ε-2-cell from the
> blocked ideal world to the blocked real world.

{{stmt AC.available_iff_approxCell}}

> **Theorem 5.4 (availability from security).** A simulator that commutes with blocking up to `δ`
> turns security into availability. When it commutes exactly, availability is free.

{{stmt AC.Secure.available}}

{{stmt AC.Secure.available_of_equiv}}

Constructions see the protocol and the simulator only up to `≈`:

{{stmt AC.ConstructsAgainst.of_equiv}}

### Composition

> **Theorem 5.5 (composition).** Constructions compose sequentially and in parallel, and are
> preserved by framing. Each step's error is evaluated at the distinguisher with the rest of the
> composite absorbed.

{{stmt AC.ConstructsAgainst.refl}}

{{stmt AC.ConstructsAgainst.seq}}

Two resources side by side form a pair, with honest ports grouped with honest ports and
adversarial with adversarial: the tensor of coPara 1-cells.

{{full AC.Converter.pair}}

{{stmt AC.ConstructsAgainst.par}}

{{stmt AC.ConstructsAgainst.frame}}

Admissible simulators are closed under what `seq` and `par` do to them:

{{stmt AC.Admissible.q_comp}}

{{stmt AC.Admissible.q_par}}

---

## §6 Restricted distinguishers

Security against a class `𝒟` of distinguishers is part of every definition of §5: `Secure`,
`Available` and `ConstructsAgainst` take the class as their first argument, and `Constructs` is the
class of all distinguishers. Fewer distinguishers and looser errors weaken a construction:

{{stmt AC.ConstructsAgainst.mono}}

The core never says what "efficient" means. A composition theorem against classes holds whenever
the classes are closed under the absorptions its proof performs: the hypotheses `ca` and `cs` of
`seq` and `par` above. These closure hypotheses are where a complexity notion enters, and an
instance package discharges them for its own notion of efficiency. Against all distinguishers they
hold by `simp`, their default proof.

Adaptive constructions (§8) take classes the same way: `AdvConstructsAgainst` is available against a
class and secure against the classes of an adversary model, and restricting both to a class `𝒟` is
Theorem 8.8.

---

## §7 Parties and local protocols

Without further restriction, a protocol `π : HR ⟶ HF` may let one honest party read another's
ports. A security statement is only meaningful for a **local** protocol: one converter per party,
the parties side by side. Locality is part of the data. A party structure is a binary tree whose
leaves are the parties, and a local protocol is a family of party converters together with their
tensor.

{{full AC.Parties}}

{{full AC.Parties.iface}}

{{full AC.Parties.tensor}}

The tensor is functorial, so local protocols compose party by party:

{{stmt AC.Parties.tensor_id}}

{{stmt AC.Parties.tensor_comp}}

{{stmt AC.Parties.tensor_both}}

{{stmt AC.Constructs.seq_local}}

{{stmt AC.Parties.tensor_frame}}

---

## §8 Adaptive corruption

We commit to one published definition: **CC-adaptive security**, Definition 7 of Hirt–Liu-Zhang–Maurer,
*Adaptive Security of Multi-Party Protocols, Revisited* (TCC 2021, "HLM"), with the corruption model of
their §3. Static security (their Def 8) and UC-adaptive security (their Def 9) are stated in the same
model.

**Translation.**

| HLM | ac-core | |
|---|---|---|
| free interface `W`, input `corrupt` | honest-side ports labelled by the party they corrupt (`ℓ`) | same thing |
| protocol engines as resources | corruptible protocols `ρ : HT ⟶ HU ⊕ A`, coPara 1-cells; real world `R̄ ≫ ρ̄` | reformulation, argued in the paper |
| behaviour upon corruption (passive, active, erasures) | left to the protocol: not in the core | left open on purpose (§9): HLM's systems may wait on the adversary, ours are call-return |
| guarantee until `E_X ∨ E_Z` | against distinguishers that never corrupt a party of `X` and stay in `Z` | reformulation, **proved equivalent** (`respects_iff_until`) |
| `σ_X` sees the inputs of parties outside `X` | the ideal is a family `F X`, given as data | same thing (HLM fn. 5) |
| Def 7, Def 8, Def 9 | `AdvModel.Adaptive`, `AdvModel.Static`, `UCAdaptiveConstructs` | same thing |

**Availability** is required with nobody corrupted: in AC it is the guarantee when nobody attacks.

### Definitions

{{full AC.lab}}

{{full AC.Prog.Within}}

{{full AC.Converter.Respects}}

{{full AC.Converter.Transparent}}

{{full AC.Prog.Upfront}}

{{full AC.respecting}}

{{full AC.AdvModel}}

{{full AC.AdvModel.Adaptive}}

{{full AC.AdvModel.Static}}

{{full AC.AdvModel.Honest}}

{{full AC.AdvModel.le}}

{{full AC.AdvModel.restrict}}

{{full AC.Converter.act}}

{{full AC.Converter.realWorld}}

{{full AC.AdvConstructsAgainst}}

{{full AC.AdvConstructs}}

{{full AC.UCAdaptiveConstructs}}

### Theorems

> **Theorem 8.1 (closure).** A distinguisher with a transparent converter absorbed corrupts no more
> than the distinguisher did. Every composition theorem below rests on this.

{{stmt AC.Converter.Respects.comp}}

> **Theorem 8.2 (static is a submodel; HLM Lemma 4).**

{{stmt AC.AdvModel.static_le_adaptive}}

{{stmt AC.AdvConstructsAgainst.mono}}

{{stmt AC.AdvConstructs.mono}}

{{stmt AC.AdvConstructs.static}}

> **Theorem 8.3 (UC-adaptive ⇒ CC-adaptive; HLM Lemma 7).**

{{stmt AC.UCAdaptiveConstructs.adaptive}}

> **Theorem 8.4 (sequential composition; HLM Lemma 3(1)).** For one honest set it is `seq` for a
> corruptible protocol; for an adversary model it is that, for every honest set.

{{stmt AC.ConstructsAgainst.seqC}}

{{stmt AC.AdvConstructs.seq}}

> **Theorem 8.5 (frame; HLM Lemma 3(2)).**

{{stmt AC.AdvConstructs.frame}}

> **Theorem 8.6 (parallel composition; ours).** Adversary structures `Z₁`, `Z₂` combine to
> `Z₁ ∩ Z₂`, which is the product structure when each `Zᵢ` constrains only its own parties. A global
> threshold ("at most t corruptions overall") is not of this form, and such statements do not
> compose in parallel. That limitation is cryptographic, not formal.

{{stmt AC.AdvConstructs.par}}

> **Theorem 8.7 (no corruption ports).** Without corruption ports, an adaptive construction is a
> family of ordinary constructions.

{{stmt AC.advConstructs_noCorruption}}

> **Theorem 8.8 (against a class).** Restricting an adaptive construction to a class of
> distinguishers `𝒟` — the efficient ones, in a computational statement — restricts availability and
> every guarantee alike, and the errors need bounding only on `𝒟`. This is how a computational bound
> becomes an adaptive statement, as `ConstructsAgainst.mono` does for a single construction.

{{stmt AC.AdvConstructs.restrict}}

> **Theorem 8.9 (the equivalence lemma).** With a default answer `⊥` on every port, being
> ε-close against the distinguishers that respect `good` is being ε-close *until* `good` fails, i.e.
> HLM's until-projection, with the error at a distinguisher read at its truncation.

{{full AC.runUntil}}

{{stmt AC.respects_iff_until}}

---

## §9 Not in the core

- **Quantum adaptive corruption.** HLM is classical. Letting a simulator see the inputs of parties
  outside `X`, or leaking a corrupted party's state, means copying, which is not possible for
  quantum data. The core keeps both as data (the ideal family `F X`, the protocol's behaviour on
  corruption), so its definitions are not wrong for quantum. Which choices are *meaningful* for
  quantum is open research.
- **Corruption behaviour.** HLM leave it free ("one can model different types of corruption"),
  and so does the core. Their systems can wait on the adversary: an actively corrupted party's
  inputs are "made available to A, who then decides". Ours are call-return: a converter answers and
  never asks its outside. Such behaviour is therefore an *encoding* chosen by a protocol, for
  instance answers the adversary programs in advance. The core fixes none, so that more general
  encodings remain possible; each one carries its own justification.
- **Asymptotics.** A security parameter, negligible errors and families of systems belong to a
  layer above the core. They are families of the statements above indexed by `n`.
- **Instances.** Classical (VCVio) and quantum (physlib) models of §0, with their notions of
  efficiency for §6, are separate packages.

### Dictionary: Hermida–Tennent ↔ ac-core

| Hermida–Tennent (2009) | ac-core |
|---|---|
| `C(x: jΣ)`, 1-cells `(f, w) : x ⊗ j(w) → y` | `coPara_S(𝒞)`, 1-cells `(M, f : X ⟶ Y ⊗ M)` (dual) |
| `Σ`, `j : Σ → C` strong monoidal | admissible morphisms `S`, a wide monoidal subcategory |
| 2-cells `h : w → w'` in `Σ` | admissible `r : M ⟶ M'` — simulators |
| expansion–raw factorisation (Lemma 2.6) | `CoPara.compOfHomIso`: composite ≅ postcomposite |
| well-definedness of `F|ᵈₓ` (Thm 2.7) | `CoPara.Cell.block`; availability from security |
| `C[x: jΣ] = π₀` of hom-categories | not used: security is a directed 2-cell, not a zig-zag |
