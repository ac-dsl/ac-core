# ac-core

The categorical core of the AC DSL. It fixes the security model, and nothing else. It depends on
Mathlib only (v4.34.0). Language, helpers and the classical (VCVio) and quantum (physlib)
instances are separate packages built on it.

**Read [`doc/core.md`](doc/core.md)**: the literate account of the core — every definition and
theorem spliced verbatim from the sources, with proofs elided — written as the basis of a paper.

**To read the definitions, read the `Defs` files** (`AC/System/Defs.lean`, `AC/CoPara/Defs.lean`,
`AC/Security/Defs.lean`, plus `AC/Model.lean`, `AC/SetoidSMC.lean`, `AC/Sys.lean`); every other file
is the theory of one of them. `AC.lean` has the map.

## What it states

| § | Statement | Lean |
|---|---|---|
| 0 | A **model** is a symmetric monoidal category `C` that is affine (the unit is terminal), has classical **registers** with `case`, and an **acceptance** probability. | `AC.Model` |
| 1 | **Interfaces** are ports, each with question and answer objects of `C`. **Programs** are finite trees of questions and register looks. | `AC.Interface`, `AC.Prog` |
| 2 | A **resource** is a Mealy machine internal to `C`, its state threaded linearly (so it works for quantum memory). A **converter** is a Mealy machine whose steps are programs over its inside. **Simulations** are two-sided state maps. | `AC.Resource`, `AC.Converter`, `AC.Converter.Hom` |
| 3 | **`Sys C` is a symmetric monoidal category enriched in setoids**: interfaces, raw converters, contextual equivalence `≈`, tensor `⊕`, unit `∅`, relays as structural maps. Its quotient is a Mathlib `SymmetricCategory`. | `AC.Sys`, `AC.SysQ` |
| 3 | Every simulation gives `≈`. For resources, `≈` is indistinguishability, and in `SysQ C` distinguishers separate states. | `AC.Converter.Hom.equiv`, `AC.resource_equiv_iff` |
| 4 | **`coPara_S(𝒞)` is a bicategory** (Mathlib `Bicategory`), for admissible 2-cells `S` (a wide monoidal subcategory: the allowed simulators). Dual of Hermida–Tennent's `C(x: jΣ)`. | `AC.CoPara.instBicategory` |
| 5 | **Security is an ε-2-cell** from the ideal to the real world; **perfect security is exactly a 2-cell** `F̄ ⟶ R̄ ≫ π̂`; **availability** is an ε-2-cell between blocked worlds. | `AC.secure_iff_approxCell`, `AC.perfectlySecure_iff_cell`, `AC.available_iff_approxCell` |
| 5 | **Availability from security**, for simulators that commute with blocking (up to `δ`). | `AC.Secure.available`, `AC.CoPara.Cell.block` |
| 5 | Constructions compose: `refl`, `seq`, `par`, `frame`; errors are functions of the distinguisher, each at an absorbed distinguisher. | `AC.Constructs.seq`, `.par`, `.frame` |
| 6 | Security against **classes of distinguishers**; `seq`/`par` hold when the classes are closed under the absorptions of the proof. | `AC.ConstructsAgainst.seq`, `.par` |
| 7 | **Local protocols**: one converter per party, side by side; they compose party by party. | `AC.Parties.tensor`, `AC.Constructs.seq_local` |

All results use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Not here (yet)

- **Adaptive corruption**: moving a party's ports into the coparameter mid-run. Needs a design
  decision on what the adversary sees on a corrupted party's ports.
- Asymptotic security (families indexed by a security parameter, negligible errors).
- Instances: classical (VCVio) and quantum (physlib), with their notions of efficiency.

## Building

```
lake build                    # or ./build.sh, which shows only diagnostics
python3 scripts/literate.py   # regenerate doc/core.md from doc/core.lit.md
python3 scripts/literate.py --check   # fail if doc/core.md is stale
```

A clean build of the package (Mathlib already built) takes about 20 s.
