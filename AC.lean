/-
# ac-core: the categorical core of the AC DSL

* §0 `AC.Model` — the model `C`: symmetric monoidal, affine, registers, acceptance.
* §1–2 `AC.Prog`, `AC.Converter`, `AC.Laws`, `AC.Par`, `AC.Relabel` — interfaces, finite
  programs, resources as Mealy machines over `C`, converters, simulations, side-by-side
  composition, relays.
* §3 `AC.Equiv`, `AC.SetoidSMC`, `AC.Sys` — observation, distance, contextual equivalence;
  `Sys C`, the symmetric monoidal category (enriched in setoids) of interfaces and converters.
* §4 `AC.CoPara`, `AC.Pair` — coPara over `Sys C`, where the adversary lives; resources side by
  side.
* §5 `AC.Security` — security and availability as (approximate) 2-cells of coPara; `refl`, `seq`,
  `par`, `frame`.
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
