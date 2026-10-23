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

## The stack

**What each package holds** (user, 2026-10-23); the test for where anything new goes:
- **ac-core**: the bare minimum to obtain workable proofs.
- **ac-lang**: the bare minimum to make the language usable.
- **ac-helpers**: everything that makes using the language ergonomic.
- **ac-classical**, **ac-quantum**: what the language's primitives mean in one model.

`ac-core` ← `ac-lang` ← `ac-helpers`; `ac-classical` depends on `ac-lang` (as `ac-quantum` will),
`ac-otp` (the driving example) on `ac-classical` and `ac-helpers`. ac-core fixes the security model and nothing else: the model (§0), systems and
`Sys C` (§1–3), coPara (§4), security, availability, distinguisher classes, local protocols and
adaptive corruption (§5–8). It depends on Mathlib only and contains **no instance of its model**:
every theorem is over an abstract `C`. Every change to it needs the user's approval (rule 0).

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
- **Downstream proof time beats LOC here** (rule 0). E.g. `parR` stays primitive rather than swap ≫ `parL` ≫
  swap, which would put relay states into every concrete converter.
- **Literate doc.** `doc/core.md` splices definitions and statements verbatim and is the basis of a
  paper; it must never be stale. New public story-level declarations get a place in it.
- **Hygiene.** No `sorry`; headline results use only `propext`, `Classical.choice`, `Quot.sound`.
  `papers/` holds reference PDFs and is never committed; if a paper is missing, ask the user to drop
  it there rather than scraping mirrors.

## Pending in ac-core

Three tasks from ac-otp (findings C2–C4), agreed with the user and landed on 2026-10-22. None
changes what a definition means or a theorem states. Baseline before them (clean `stack.sh`):
ac-core 32 s, ac-lang 93 s, ac-helpers 5 s, ac-classical 14 s, ac-otp 26 s.

- [x] **1. `pair`, `absorbR/L`, `Parties.Party/iface/tensor` are `@[reducible]`** (`b3fc97c`). The
  recursion reduces as it should (tests by `with_reducible rfl` in `Compose.lean`, `Protocol.lean`);
  ac-otp defines `otp` with `Parties.tensor`. One cost: `simp` now sees `(W.pair W').q` as a `comp`,
  so lemmas on `pair` (`q_pair`) lose to `q_comp`; rewrite with them first (`pair_absorbR/L`).
  Timing: ac-core 37 s against 37 s (alternating A/B); ac-lang, each module elaborated
  sequentially, 223.9 s against 226.1 s. Whole clean builds vary by ±15% with load: compare A/B.
- [x] **2. Computing a composite's step** (`59e50aa`). Projections as `rfl` equations next to their
  definitions (`comp_answer`, `toRes_step`, `toConv_answer`, `relay_answer`, `restrictL/R_step`,
  `Relabel.mid_f_*`), and `AC/Unfold.lean`: `equiv_of_hom` and `ac_unfold`, which also unfolds
  `pair`/`absorb`/`tensor` and evaluates through `eval_subst`, so `(W.comp α).toRes` computes with
  no rewriting into `attach` form. *Declined:* port equations for the other relabellings: no example
  uses them, and in the default set they cost the pad's simulations 7%. The larger set costs ac-otp
  3–5% heartbeats (`realBlocked_idealBlocked` 25.3k → 26.2k), the price of dropping its hand-written
  `rw`s. Stack: 32/91/4/12/24 s.
- [x] **3. Simulations up to an invariant** (stack: 31/91/4/11/23 s). `Resource.HomOn` (`Laws.lean`),
  `HomOn.obs_eq` (`Equiv.lean`), `equiv_of_homOn` (`Unfold.lean`); doc §3 next to
  `Converter.Hom.equiv`. *Changed from AC_DSL:* no `idem` field and no `run_normal` induction. The
  proof is two ordinary simulations through the resource that normalises before each step,
  `normalSelf` (`h := I`) and `normalHom` (`h := I ≫ h`), so idempotence is never used; 60 lines
  with `obs_eq` and `equiv_of_homOn`, against AC_DSL's 90. In ac-otp: the pad is one `HomOn` from the ideal world (`idealF`, `tapF` and one
  simulation gone), and a simulator that draws `c` eagerly at `init`, which no `Resource.Hom`
  proves, is proved with the kernel normaliser "nothing sent, redraw `c`" (`otp_secure_eager`).
  *Cost:* the `HomOn` takes 22.7k heartbeats against 11.8k for the two simulations it replaces
  (`step_I` 8.6k, `step` 13.5k). Computing the composite's step (`ac_unfold`, `det_norm`) is 5.0k
  and 6.0k of these, paid twice because each field computes it; the rest is closing the goals on
  the composite's state rather than a hand-made flat one. The flat route is the same principle:
  `HomOn` is `Hom normal R` plus `Hom normal S`, with the middle resource derived from `R`, where the
  flat route has the user write a smaller one, computed once. Both stay available (`Resource.Hom`
  is unchanged); choose per proof. The eager simulator (22.6k) has no direct `Resource.Hom` to the
  real world, but a flat ideal world with kernel maps to both `idealE` and `realF` probably does
  (unchecked).
- [x] **Tasks 2–3's tools moved to ac-helpers** (2026-10-23, by the package roles above).
  `Resource.HomOn` with `obs_eq`, `equiv_of_hom`, `equiv_of_homOn` and `ac_unfold` are now
  `ACHelpers/Core/{HomOn,Unfold}.lean`, same names: workable proofs do not need them (a `HomOn` is two
  `Resource.Hom`s through `normal`; ac-otp did `ac_unfold`'s work by hand). ac-core keeps the
  `@[reducible]` attributes and the projection equations; `Laws.lean`, `Equiv.lean`, `AC.lean` and
  `doc/core.lit.md` are as before tasks 2–3. ac-lang cannot use the tools (it is below ac-helpers);
  if it ever needs one, argue its place in ac-core again. ac-otp's heartbeats are unchanged.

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
  UC-adaptive claim is ever needed, give it an `…Against` form as `AdvConstructs` has (agreed for
  `AdvConstructs` on 2026-10-22; ask again for this one).
- **§6 is used by ac-lang** (2026-10-23): a claim's `c.strength` is the claim against a cost model's
  budget classes, `ConstructsAgainst (M.cls b) (M.cls b) …` by `ConstructsAgainst.mono`, or
  `AdvConstructsAgainst` by `AdvConstructs.restrict` (`ACLang/Target/Cost/Basic.lean`). No step is
  yet *proved* only against a class, so `seq`/`par`/`frame` with non-trivial closures are still
  exercised only by their own theorems (ac-lang's `security-is-core.md`, subtask 7).
- **Candidate promotions from ac-lang**, only with the user's agreement: the generic corruption
  wrapper with its theorem `programmed ≈ default ; κ`, if it becomes *the* HLM encoding everyone
  uses; `pow` (n-fold power, `ACLang/Target/Pow`), whose `ConstructsAgainst.pow` holds only for all
  distinguishers.
- **From ac-otp** (2026-10-22; details and numbers in `../ac-otp/AGENTS.md`, findings C1–C7). The
  pad is proved on the core as it is: Kleisli state maps (`Resource.Hom` in `KlPMF`) are stochastic
  simulations, and the coupling is one. Tasks 1–3 above came from it; the rest:
  - *Blockers up to `≈`* (C5). `seq` needs the blockers to agree syntactically at the joint, and
    `of_equiv` moves only `π` and `σ`; ac-otp restated the pad to fit `frame`'s `βKEY ‖ βAUT`.
    Candidate promotion: ac-lang's `ConstructsAgainst.retarget` (with `congr_block`), or an
    `of_equiv` for `βR`, `βF`.
  - *For the record* (C6): availability via `Secure.available_of_equiv` cost a tenth of a direct
    proof (2.7k vs 24.8k heartbeats); `seq`, `par`, `frame`, `mono` with their `by simp` closures
    cost under 500 each.
  - *Not proposed* (rule 0: neither security nor speed): C7's frictions, `AC.dist` clashing with
    Mathlib's `dist` under `open AC` and no dot notation for `Converter.Equiv.symm`/`trans` on
    `h : α ≈ β`. C5 stays a candidate until a second example needs it.
- **The paper** itself: `doc/core.md` is its skeleton; nothing written beyond it.
- **Considered and declined** in the diet (do not redo without a new reason): `parR` via the swap
  (above); bundling a construction's data into a `structure` (section variables read as well, and
  error expressions got longer).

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

- **Proof tools for the core are in ac-helpers** (`ACHelpers.Core`, importing ac-core only):
  `ac_unfold` computes a composite's step as morphisms of `C`; `Resource.HomOn` is a simulation up to
  an invariant.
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
- **The Mathlib pin is the stack's.** Dependents set `packagesDir = "../ac-core/.lake/packages"`, so
  bumping Mathlib here bumps every package; build them all after a bump.

## Pending elsewhere

- **Packaging**: nothing is published. Dependents use `path = "../ac-core"` and the shared
  `packagesDir`; both become git requires once ac-core is published.
- **ac-otp**: the one-time pad on ac-core directly (`../ac-otp/AGENTS.md`): phases 1–4 proved
  (2026-10-22), findings in "Pending in ac-core" above; phase 5 (the ac-lang claim) is blocked on
  ac-classical.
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
with `scripts/stack.sh`.
