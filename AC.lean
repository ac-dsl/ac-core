/-
# ac-core: the categorical core of the AC DSL

`doc/core.md` is the literate account of this package, spliced verbatim from these sources.

**To read the definitions, read the `Defs` files**; the other files are their theory.

| layer | definitions | theory |
|---|---|---|
| §0 the model | `AC/Model.lean` | — |
| §1–3 systems | `AC/System/Defs.lean` | `AC/System/*.lean` |
| §3 setoid-enriched SMCs, quotient | `AC/SetoidSMC.lean` | `AC/Quotient.lean` |
| §3 `Sys C` | `AC/Sys.lean` (the theorem) | `AC/Sys/Lemmas.lean`; `AC/SysQ.lean` (equations, up to `≈`) |
| §4 coPara | `AC/CoPara/Defs.lean` | `AC/CoPara.lean` (the bicategory) |
| §5–8 security, adaptive corruption | `AC/Security/Defs.lean` | `AC/Security/*.lean` |
-/
import AC.Model
import AC.System.Defs
import AC.System.Prog
import AC.System.Converter
import AC.System.Laws
import AC.System.Par
import AC.System.Relabel
import AC.System.Equiv
import AC.SetoidSMC
import AC.Sys.Lemmas
import AC.Sys
import AC.Quotient
import AC.SysQ
import AC.CoPara.Defs
import AC.CoPara
import AC.Security.Defs
import AC.Security.Compose
import AC.Security.Categorical
import AC.Security.Protocol
import AC.Security.Adaptive
import AC.Security.Halting
import AC.System.HomOn
import AC.System.Transfer
import AC.System.Unfold
import AC.System.Leaves
import AC.System.Pair
import AC.System.Reshape
