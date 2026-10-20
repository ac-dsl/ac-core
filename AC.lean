/-
# ac-core: the categorical core of the AC DSL

`doc/core.md` is the literate account of this package, spliced verbatim from these sources.

* §0 `AC.Model` — the model `C`: symmetric monoidal, affine, registers, acceptance.
* §1–2 `AC.Prog`, `AC.Converter`, `AC.Laws`, `AC.Par`, `AC.Relabel` — interfaces, finite
  programs, resources as Mealy machines over `C`, converters, simulations, side-by-side
  composition, relays.
* §3 `AC.Equiv`, `AC.SetoidSMC`, `AC.Sys`, `AC.Quotient` — observation, distance, contextual
  equivalence; `Sys C`, the symmetric monoidal category (enriched in setoids) of interfaces and
  converters, and its quotient, a Mathlib `SymmetricCategory`.
* §4 `AC.CoPara` — `coPara_S(𝒞)` as a Mathlib `Bicategory`, for admissible simulators `S`;
  blocking; ε-2-cells.
* §5 `AC.Pair`, `AC.Security`, `AC.Categorical` — security and availability; `refl`, `seq`, `par`,
  `frame`; their reading as (ε-)2-cells of `coPara_S(Sys C)`; availability from security.
* §6 `AC.Classes` — restricted classes of distinguishers.
* §7 `AC.Protocol` — parties and local protocols.
-/
import AC.Model
import AC.Prog
import AC.Converter
import AC.Laws
import AC.Par
import AC.Relabel
import AC.Equiv
import AC.SetoidSMC
import AC.Sys
import AC.CoPara
import AC.Pair
import AC.Security
import AC.Quotient
import AC.Categorical
import AC.Classes
import AC.Protocol
