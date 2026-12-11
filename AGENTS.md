# ac-core: state, pending work, and what dependents owe

For agents picking up work on the AC stack. Keep it short; update it when an item lands or a decision
is made. The account of the core is `doc/core.md` (generated from `doc/core.lit.md`); the history is
in git. **§ Working on the stack applies to every package**, and the other `AGENTS.md` files point
here.

## Working on the stack

These rules exist because decisions made in conversation were lost between sessions, more than once.

0. **Priorities, in this order** (user, 2026-10-22):
   1. **Security.** If ac-core's definitions are wrong, the whole stack is useless. Nothing below
      may weaken what a definition means or what a theorem proves.
   2. **Performance.** The time to build and check the stack, above all the proofs written on it.
      A way of doing things that cuts it, without contradicting 1, is worth having, in ac-core too.
   3. **Everything else**: lines of code, uniformity, elegance, convenience.

   **Every change to ac-core needs the user's approval, whatever its reason.** The priorities decide
   whether a change is worth *proposing* at all. Before proposing one, answer two questions in the
   proposal: *does it change what any definition means or any theorem states?* and *does it make the
   stack measurably faster?* Give numbers: `scripts/stack.sh` prints each package's time, and
   `#count_heartbeats in` measures a proof. A change that is neither needed for security nor
   measurably faster is usually not worth proposing. The aim is to keep the stack from growing into
   a large, sloppy codebase.
1. **The repo is the memory.** Decisions, open points and findings go into the `AGENTS.md` of the
   package they concern, or into a plan under its `plans/`, in the same commit as the work. Session
   summaries and an agent's private memory are not a record. If something was decided in
   conversation, write it down before the session ends.
2. **Findings go where they belong.** Something found while working on a package that concerns
   another one is added to that package's `AGENTS.md` ("Pending in …"). This is how what downstream
   work learns reaches ac-core. Changes to ac-core's code need the user's approval (rule 0); adding
   to its pending list does not.
3. **Check the whole stack.** After any change that something builds on, run
   `ac-core/scripts/stack.sh`: every package, in dependency order, tests and doc checks included.
   Every `build.sh` exits non-zero on failure.
4. **Commit at every green step**, one subtask per commit, and never `git stash`, `reset` or
   `checkout` over uncommitted work. Commit only when the user has allowed it for the task; if not,
   say what is uncommitted.
5. **Plans for other agents** live in `plans/` of the package they change. Each subtask has a goal,
   files, and a *done when*; mark it `[~] (who, date)` when started and `[x] (commit)` when landed.
   Questions only the user can answer are listed in the plan, not guessed.
6. **Example-driven.** A feature for proofs is justified by an example that needs it; `../ac-otp` is
   the first. Crypto definitions are battle-tested ones, ported faithfully (§ Constraints).
7. **Fold first** (user, 2026-11-16). Every new layer of structure that generated code or a general theorem
   introduces (a combinator, a wrapper, a placement) ships, in the same commit, with its **evaluation lemma**:
   - The lemma is proved once, generically, by induction or by its definition.
   - It states what the layer amounts to in the vocabulary the proofs above it already use (positional maps,
     `backMap`, `toFront`, code evaluated).
   - Proofs rewrite with it and never unfold the layer. A per-case unfold in a proof is a performance bug.
   - Measure one example before and after (`#count_heartbeats in`).

   Why: the same loop has run five times. Each time the first version let proofs unfold the new layer per case,
   the cost exploded, and a theorem proved once won it back:
   - generated terms unfolded to morphisms (`maxHeartbeats 0`), fixed by the deep embedding and its normal form;
   - worlds fused per claim, fixed by `fuse_q`'s lemmas;
   - hybrid worlds unfolded with `repeat erw` (1.5M), fixed by `QCode.interp` and `run_toProg_interp`;
   - handler bodies unfolded, fixed by one generated equation per handler;
   - footprint placements unfolded per port (`qlayer_secure` 131k → 228k): open.

## The stack

**What each package holds** (user, 2026-10-23); the test for where anything new goes:
- **ac-core**: the bare minimum to obtain workable proofs.
- **ac-lang**: the bare minimum to make the language usable.
- (**ac-helpers**, everything that makes using the language ergonomic, was retired 2026-12-08: its core
  tools moved to ac-core, `AC.System.*`, its fusion to ac-lang, `ACLang.Target.Fuse`.)
- **ac-classical**, **ac-quantum**: what the language's primitives mean in one model.

`ac-core` ← `ac-lang` ← `ac-classical` ← `ac-quantum`; the examples `ac-otp` and `ac-schnorr` depend on
`ac-classical`, `ac-bb84` on `ac-quantum`. ac-core fixes the security
model and nothing else: the model (§0), systems and `Sys C` (§1–3), coPara (§4), security,
availability, distinguisher classes, local protocols and adaptive corruption (§5–8). It depends on
Mathlib only and contains **no instance of its model**: every theorem is over an abstract `C`. Every
change to it needs the user's approval (rule 0).

## Constraints (do not relitigate)

- **The core is defined in the best possible way, whatever it costs downstream.** A choice in
  ac-core is justified by ac-core alone; never shape it to spare changes elsewhere. If a better
  definition breaks a dependent, the dependent changes, however large the change (user, 2026-10-22).
- **Single source of truth, kept lean.** This is where the theory is fixed, so it must stay small and
  auditable (≈4,300 lines; CatCrypt's ~800K is the cautionary tale). Growth is an active cost:
  estimate the lines before adding, and add nothing that makes the categorical structure "explode".
  Instance-specific matters (corruption behaviours, efficiency, cost) go downstream.
- **The categorical definitions are the definitions.** Security is an ε-2-cell of coPara, perfect
  security a 2-cell; nothing is a theorem relating a separate "operational" layer.
- **Battle-tested crypto.** Adaptive corruption is HLM Definition 7 (Hirt–Liu-Zhang–Maurer, TCC 2021)
  with their §3 corruption model, ported piece by piece. No mixing of definitions from several
  papers. Every place the translation is a reformulation is listed in `doc/core.lit.md` §8 and needs
  a lemma or a paper argument.
- **Model-generic, quantum-safe.** The model is an SMC with `Affine`, `Register`, `Accept`. No
  coproducts (CPTP has none), no iteration (answers are finite programs), no copying. Systems are
  call-return: a converter answers questions and never pushes to its outside.
- **One notion of security, this one.** Security is an ε-2-cell against a class of distinguishers
  (`Secure`, `Available`, `ConstructsAgainst`, `AdvConstructsAgainst`, `UCAdaptiveConstructs`, and
  their special cases `Constructs`, `AdvConstructs`). No package may state security any other way;
  this is the reason the core exists.
- **No complexity or cost notion.** Restricted distinguishers are a class `𝒟`; composition theorems
  take closure-under-absorption hypotheses, which is where downstream efficiency enters.
- **Corruption behaviour is data.** Passive, active, erasures: left to the protocol, deliberately open
  (doc §9): since systems are call-return, a behaviour where a corrupted party waits on the adversary
  is an encoding a protocol chooses (ac-lang justifies one, `programmed ≈ default ; κ`), and the core
  fixes none. The leaky ideal is a family `F X` given as data.
- **Layout.** Definitions in the `Defs` files (plus `Model`, `SetoidSMC`, `Sys`); every other file is
  their theory. Statements on raw converters; equations proved in `SysQ` with `sysq`. Shared data as
  section `variable`s, not bundled structures.
- **Quotient vs setoid** is chosen on simplicity and proof cost alone; the user has no bias.
- **Downstream proof time beats LOC here** (rule 0). E.g. `parR` stays primitive rather than
  swap ≫ `parL` ≫ swap, which would put relay states into every concrete converter.
- **Literate doc.** `doc/core.md` splices definitions and statements verbatim and is the basis of a
  paper; it must never be stale. New public story-level declarations get a place in it.
- **Hygiene.** No `sorry`; headline results use only `propext`, `Classical.choice`, `Quot.sound`.
  `lake lint` (Batteries' linters, `LINT=1 scripts/stack.sh`) passes. 2026-10-31, approved by the user,
  rule 0 answered: no definition's meaning changed and nothing got faster or slower (stack times
  unchanged); 28 docstrings; `whiskerRight_conj`, `whiskerLeft_conj` renamed `whiskerRightConj`,
  `whiskerLeftConj` and the `nat_tac` syntax named; two `simp` attributes that could never fire dropped
  (`q_id_whiskerRight`, `q_whiskerLeft_id`); eight theorems no longer take an instance they never used
  (`omit`: `CoPara.id_M`, `id_f`, `comp_M`, `comp_f`, `secure_iff_approxCell` without `Admissible S`;
  `Prog.within_precomp`, `Converter.transparent_relay`, `Parties.tensor_both` without `Model C`), which
  only makes them more general.
  `papers/` holds reference PDFs and is never committed; if a paper is missing, ask the user to drop
  it there rather than scraping mirrors.

## Pending in ac-core

- **Argued on paper, not in Lean** (§8 table): corruptible protocols `ρ : HT ⟶ HU ⊕ A` as coPara
  1-cells with extra outer ports, versus HLM's protocol engines as resources plus wiring.
- **Until-projection** (`runUntil`, `respects_iff_until`) is defined by how a distinguisher runs
  against the halted world, not as a stateful halting converter, and assumes a default answer `⊥` on
  every port. Faithful in our view; a referee may ask.
- **Parallel composition is ours** (`AdvConstructs.par`, T7): adversary structures combine as
  `Z₁ ∩ Z₂`. Global thresholds ("≤ t corruptions overall") do not compose in parallel; that is
  cryptographic, but the lifting lemma needs a paper argument. Likewise HLM Lemma 3's `seq` glosses
  over exposing the inputs of parties outside `X`; `AdvConstructs.seq` makes it explicit.
- **Quantum adaptive corruption**: open research, deprioritised (quantum AC papers use static
  corruption or none). Which leaks and simulator views are meaningful without copying is unsettled.
- **Asymptotics** (security parameter, negligible errors): a layer above the core, as families of
  the statements here indexed by `n`. Not started; no package owns it yet.
- **`UCAdaptiveConstructs` against a class**: it still fixes both classes. If a computational
  UC-adaptive claim is ever needed, give it an `…Against` form as `AdvConstructs` has (ask first).
- **§6 is used by ac-lang** (2026-10-23): `c.strength` is the claim against a cost model's budget
  classes, by `ConstructsAgainst.mono` or `AdvConstructs.restrict` (`ACLang/Target/Cost/Basic.lean`).
  No step is yet *proved* only against a class, so `seq`/`par`/`frame` with non-trivial closures are
  exercised only by their own theorems (ac-lang's `security-is-core.md`, subtask 7).
- **Blockers up to `≈`** (ac-otp C5): `seq` needs the blockers to agree syntactically at the joint,
  and `of_equiv` moves only `π` and `σ`. Candidate, once a second example needs it: ac-lang's
  `ConstructsAgainst.retarget` (with `congr_block`), or an `of_equiv` for `βR`, `βF`.
- **Candidate promotions from ac-lang**, only with the user's agreement: the generic corruption
  wrapper with its theorem `programmed ≈ default ; κ`, if it becomes *the* HLM encoding everyone
  uses; `pow` (n-fold power, `ACLang/Target/Pow`), whose `ConstructsAgainst.pow` holds only for all
  distinguishers.
- **Four unreferenced lemmas** (found 2026-10-31 by scanning the library, the tests, both examples and the
  manuals): `Converter.equiv_def`, `Register.case_iso_left`, `dist_congrD`, `dist_nonneg`. Not lint, so
  not part of the approval above; delete them if the user agrees.
- **The paper** itself: `doc/core.md` is its skeleton; nothing written beyond it.

**Landed from ac-otp** (C2–C4, 2026-10-22/23; numbers in the commits): `pair`, `absorbR/L` and
`Parties.Party/iface/tensor` are `@[reducible]`, and a composite's projections are `rfl` equations
next to their definitions. The tools built on them (`ac_unfold`, `equiv_of_hom`, `Resource.HomOn`)
went to ac-helpers by the package roles, and back to ac-core (`AC.System.*`) when it was retired. No definition's meaning changed, and the stack is no slower.

**Considered and declined** (do not redo without a new reason):
- `parR` via the swap (§ Constraints).
- Bundling a construction's data into a `structure`: section variables read as well, and error
  expressions got longer.
- Port equations for the relabellings other than `Relabel.mid`: no example uses them, and in
  `ac_unfold`'s set they cost ac-otp's simulations 7%.
- AC_DSL's `idem` field on `HomOn`: never needed, since a `HomOn` is two `Resource.Hom`s through
  the resource that normalises before each step.
- ac-otp's C7 frictions (`AC.dist` against Mathlib's `dist` under `open AC`, no dot notation for
  `≈`'s `symm`/`trans`): neither security nor speed (rule 0).

## Requirements on dependent packages

A model package (ac-classical, ac-quantum, …) must provide:

- **The model**: `Category`, `MonoidalCategory`, `SymmetricCategory` and `AC.Model C` (`Affine`, with
  the unit terminal; `Register C Bool`; `Accept`, a probability in `[0, 1]`).
- **Registers** `AC.Register C X` for every classical type its programs branch on, with all six laws
  (`case_point`, `comp_case`, `case_comp`, `case_context`, `whiskerLeft_case`,
  `case_whiskerRight`). There is no η-law: `case` is not a coproduct, so a handler that reads and
  forwards a classical value is not `≈` a pass.
- **Its notion of efficiency**, if it wants computational security: distinguisher classes `𝒟`, and
  proofs that they are closed under the absorptions `seq`/`par`/`frame` perform. Against all
  distinguishers (`Constructs`) these hold by `simp`. Cost belongs to how a distinguisher is written
  (a class of denotations of programs within a budget), not to the model's morphisms: a costed
  Kleisli category `X → PMF (Y × Cost)` has no terminal unit, so it is not an `AC.Model`.
- **Security in the core's terms only**: computational claims and assumptions conclude `Secure` /
  `ConstructsAgainst` / `AdvConstructs` against those classes, never a notion of their own.
- **Default answers** `dflt : ∀ i, 𝟙_ C ⟶ P.Out i` wherever it uses the until-projection reading.
- **For quantum**: a justification of the ideal family `F X` and the corruption behaviour, since
  HLM's choices copy data.

Any package proving things over the core should know:

- **Proof tools for the core are in `AC.System`** (`Unfold`, `HomOn`, `Leaves`, `Pair`, `Reshape`, `Transfer`):
  `ac_unfold` computes a composite's step as morphisms of `C`; `Resource.HomOn` is a simulation up to
  an invariant. A `HomOn` computes each step twice; where a flat world is easy to write, two
  `Resource.Hom`s through it are cheaper (ac-otp: 11.8k heartbeats against 22.7k).
- **`pair` is reducible**, so `simp` sees `(W.pair W').q` as a `comp` and `q_comp` beats `q_pair`:
  rewrite with lemmas on `pair` first (`pair_absorbR/L`).
- **Availability from security is cheap**: `Secure.available_of_equiv` cost ac-otp 2.7k heartbeats
  against 24.8k for a direct proof; `seq`, `par`, `frame`, `mono` with `by simp` closures < 0.5k.
- **Prove equations with `sysq`**, not raw `simp`: `Sys` and the quotient's monoidal instances are
  reducible, yet `P ⊕ᵢ S` and `P ⊗ S` do not always unify; `AC/SysQ.lean` has lemmas for the cases
  met so far. Mathlib's `monoidal` treats braids as atoms and does not do the interchange of two
  atoms.
- **`AdvConstructs` is a `def`, not an `abbrev`**, though it is `AdvConstructsAgainst` at HLM's
  availability class. `AdvConstructsAgainst` is a `∀ p ∈ 𝔄, …` definition, and an `abbrev` over it
  is unfolded during unification down into that binder. There, its function arguments (`RW`, `σ`,
  `εs`, … of the honest set) meet `p.1`, which is not a pattern Lean unifies. So a theorem about
  `AdvConstructs` no longer applies to a statement written with `fun X => …` arguments; checked with
  ac-core alone (2026-10-22). `Constructs` can be an `abbrev` because `ConstructsAgainst` is a
  structure, whose head is rigid.
- **Errors are functions of the distinguisher** (`Err P := Distinguisher P → ℝ`); composites are
  sums `Σ εᵢ (αᵢ.comp D)`. Transfer along an absorbed converter is `dist_le_of_reindex`.
- **`scripts/literate.py` is shared API**: ac-lang's `build.sh` calls it with `--root/--src/--out/
  --module`. Directives `{{decl}}`, `{{stmt}}`, `{{full}}`, `{{example PATH#REGION}}` (with
  `-- #region` / `-- #endregion`). Keep it backward compatible; ac-core's defaults must regenerate
  `doc/core.md` byte for byte.
- **The Mathlib pin is the stack's.** In the development wiring dependents set
  `packagesDir = "../ac-core/.lake/packages"`, so bumping Mathlib here bumps every package; build them
  all after a bump. A release pins it by tag (`rev = "v4.34.0"`) and by the manifest's commit.

## Pending elsewhere

- **Packaging** (2026-10-31): v0.1.0 is prepared, not published. `main` of each repository keeps the
  development wiring (sibling `path` requires, the shared `packagesDir`); a release is a branch
  `release/v0.1.0` with git requires on the tag, a regenerated manifest and a CI workflow, made by
  `scripts/release.sh dry` (bare `file://` repos: the whole procedure offline, run and checked on
  2026-10-31, including `lake test` in a standalone ac-classical clone) or `scripts/release.sh publish
  https://github.com/OWNER` (pushes each package before the next is resolved). Waiting on the owner of
  the GitHub repositories; the CI workflows are unverified until the first push. After publishing,
  decide whether `main` takes the published wiring.
- **ac-otp** (`../ac-otp/AGENTS.md`): the one-time pad, done, on ac-core directly and in ac-lang;
  next, a computational pad (a PRG stream cipher).
- **ac-quantum** (physlib) does not exist yet; it will be the first instance without copying, and the
  real test of the "quantum-safe" constraint.
- **ac-schnorr** (2026-10-24): AC_Schnorr ported; its channel's bits of security show in
  `#strength`, from ac-core statements against ac-classical's VCVio classes (`../ac-schnorr/AGENTS.md`).
  It needed nothing from ac-core.
- **Old repos** (`AC_DSL`, `AC_BB84`, `AC_Schnorr`) are reference material only.

## Checking work

`./build.sh` (≈20 s clean, Mathlib built; exits non-zero on failure) and
`python3 scripts/literate.py --check`; regenerate with `python3 scripts/literate.py`. `#print axioms`
on headline theorems should show the standard three. Since everything builds on the core, finish
with `scripts/stack.sh`. Whole clean builds vary by ±15% with load, so a timing claim compares A/B
(alternating builds of both versions, or each module elaborated in turn).
Build only through `build.sh` (diagnostics only, at most 80 lines): never raw `lake build`, whose full log floods the context. A one-file check (`lake env lean F.lean`) goes through `2>&1 | head -40`.
