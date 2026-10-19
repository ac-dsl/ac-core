# ac-core

The categorical core of the AC DSL. It fixes the security model, and nothing else. It depends on
Mathlib only (v4.34.0). Language, helpers and the classical (VCVio) and quantum (physlib)
instances are separate packages built on it.

## What it states

| § | Statement | Lean |
|---|---|---|
| 0 | A **model** is a symmetric monoidal category `C` that is affine (the unit is terminal), has classical **registers** with `case`, and an **acceptance** probability. | `AC.Model` |
| 1 | **Interfaces** are ports, each with question and answer objects of `C`. **Programs** are finite trees of questions and register looks. | `AC.Interface`, `AC.Prog` |
| 2 | A **resource** is a Mealy machine internal to `C`: state, preparation, a step per port, with the state threaded linearly (so it works for quantum memory). A **converter** is a Mealy machine whose steps are programs over its inside. **Simulations** are two-sided state maps. | `AC.Resource`, `AC.Converter`, `AC.Converter.Hom` |
| 3 | **`Sys C` is a symmetric monoidal category enriched in setoids.** Objects are interfaces. Morphisms are converters, kept raw and never quotiented. Equality is **contextual equivalence** `≈`. The tensor is `⊕` and the unit is `∅`. The structural maps are relays of port relabellings. | `AC.Sys`, `AC.Converter.Equiv` |
| 3 | Every simulation gives `≈`; this is the core's single proof principle. | `AC.Converter.Hom.equiv` |
| 3 | A resource is a morphism `∅ ⟶ P` and a distinguisher a morphism `P ⟶ 𝕍`. For resources, `≈` is exactly indistinguishability by all distinguishers. | `AC.resource_equiv_iff` |
| 3 | `d_D(W, W') = \|obs(W;D) − obs(W';D)\|` is a pseudometric for each distinguisher `D`, and absorbing a converter into the distinguisher is exact. | `AC.dist`, `AC.dist_reindex` |
| 4 | **coPara(Sys C)**: a 1-cell `X ⟶ Y` is `(M, f : X ⟶ Y ⊕ M)`, with `M` the adversary's interface. A 2-cell is a morphism `r : M ⟶ M'` with `f ; (Y ◁ r) ≈ f'`, i.e. a simulator. Operations: composition, embedding, reparametrisation, identity and vertical composition of 2-cells, and whiskering. | `AC.CoPara` |
| 5 | **Security**: the simulator is an ε-2-cell from the ideal world to the real world. **Availability**: the blocking converters form an ε-commuting cospan of 2-cells. A **construction** is both. With no error, security is a 2-cell of coPara. | `AC.Secure`, `AC.Available`, `AC.Constructs`, `AC.Secure.cell` |
| 5 | Constructions compose: `refl`, `seq`, `par`, `frame`. Errors are functions of the distinguisher, each evaluated at an absorbed distinguisher. | `AC.Constructs.seq`, `.par`, `.frame` |

All results use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Not here (yet)

- The coherence axioms of coPara as a bicategory (pentagon and triangle of its 2-cells). They are
  inherited from `Sys C`, but not yet stated.
- The literal Mathlib instances, obtained by quotienting `Sys C` by `≈`. They are optional, would
  never be used in proofs, and would live in a separate file.
- Adaptive corruption: protocols as coPara 1-cells with a corruption coparameter.

## Building

```
lake build        # or ./build.sh, which shows only diagnostics
```
