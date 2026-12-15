# ac-core

The categorical core of the AC DSL. It fixes the security model, and nothing else.

**Status: v0.1.0, experimental.** All results use only the standard axioms; no `sorry`. It depends on
Mathlib only (v4.34.0). The language and the classical (VCVio) and quantum (physlib) instances are
separate packages built on it.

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
| 5 | Constructions compose: `refl`, `seq`, `par`, `frame`; errors are functions of the distinguisher, each at an absorbed distinguisher. | `AC.ConstructsAgainst.seq`, `.par`, `.frame` |
| 6 | Security against **classes of distinguishers** is built into every definition (`Constructs` = all distinguishers); `seq`/`par` hold when the classes are closed under the absorptions of the proof. | `AC.ConstructsAgainst`, `AC.ConstructsAgainst.mono` |
| 7 | **Local protocols**: one converter per party, side by side; they compose party by party. | `AC.Parties.tensor`, `AC.Constructs.seq_local` |
| 8 | **Adaptive corruption**, after Hirt–Liu-Zhang–Maurer (TCC 2021): CC-adaptive (their Def 7), static (Def 8) and UC-adaptive (Def 9) security; static ≤ adaptive, UC ⇒ CC; `seq`, frame, `par`; restriction to a class of distinguishers; equivalence with their until-projection. | `AC.AdvConstructs`, `AC.AdvConstructs.seq`, `.par`, `.restrict`, `AC.respects_iff_until` |

All results use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Not here (yet)

- Quantum adaptive corruption: which simulator leaks and corruption behaviours are meaningful for
  quantum data is open (HLM is classical). The core keeps both as data.
- Asymptotic security (families indexed by a security parameter, negligible errors).
- Instances: they are [`ac-classical`](../ac-classical) and [`ac-quantum`](../ac-quantum). Notions of
  efficiency live in the model packages.

## Building

```
./build.sh                            # fetches Mathlib's cache on first run, shows only diagnostics
python3 scripts/literate.py           # regenerate doc/core.md from doc/core.lit.md
python3 scripts/literate.py --check   # fail if doc/core.md is stale
```

If you run `lake build` directly or open the repository in an editor before building, run
`lake exe cache get` first so Lake does not compile Mathlib from source. A clean build of the
package (with Mathlib's cache) takes about 20 s.

## Where it sits

```
Core & language:   ac-core  ←  ac-lang
Shared resources:  ac-lang  ←  ac-std
Models:            ac-lang  ←  ac-classical  ←  ac-quantum
QKD library:       {ac-std, ac-quantum}      ←  ac-qkd
Protocols:         {ac-std, ac-classical}    ←  ac-otp (model C),  ac-schnorr
                   {ac-qkd, ac-otp}          ←  ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; `ac-std` holds shared model-generic
resources; a model package gives the language its meaning (`ac-classical`: probability, `PMF`;
`ac-quantum`: quantum channels, physlib); `ac-qkd` holds reusable QKD building blocks; `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples (`ac-bb84` also composes with `ac-otp` to build
`ACStd.SEC_ABORT`). Each is its own repository; clone them side by side (the `path`s in
`lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
