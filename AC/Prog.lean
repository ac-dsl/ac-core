/-
# §1–2 Interfaces, programs, and resources as Mealy machines

* An **interface** (Def 1.1) is a set of ports, each with a question and an answer object of `C`.
  Interfaces sit side by side (`⊕`, Def 1.2); `∅` has no ports.
* A **program** (Def 1.3) from `A` to `B` over `P` is a finite tree of questions to `P` and looks at
  registers: `ret`, `call`, `case`. A program over `∅` asks nothing and evaluates to a morphism
  (`Prog.eval`).
* A **resource** (Def 2.1) is a Mealy machine internal to `C`: a state object, its preparation, and
  a step `In i ⊗ State ⟶ Out i ⊗ State` per port. The state is threaded linearly — never copied,
  never curried — which is what makes the definition meaningful for quantum systems.
* `run R p` (Def 2.2) runs a program against a resource.

## Conventions that keep every rearrangement an associator

A machine's state sits on the **right** of whatever it is working on; a program's leftover data sits
on the **left** of the question it asks; a register is looked at **between** a left and a right
context (`Register.case`). With those choices running needs no braiding: every rearrangement is an
associator, and `monoidal` closes it.
-/
import AC.Model
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ## Interfaces -/

/-- **Interface** (Def 1.1): ports, and for each port the question asked there and the answer that
comes back. -/
structure Interface (C : Type u) where
  /-- The ports. -/
  Port : Type
  /-- The question at a port. -/
  In : Port → C
  /-- The answer at a port. -/
  Out : Port → C

/-- **Side by side** (Def 1.2): the ports of both, each keeping its question and answer. -/
@[reducible] def Interface.sum (P Q : Interface C) : Interface C where
  Port := P.Port ⊕ Q.Port
  In
    | .inl i => P.In i
    | .inr i => Q.In i
  Out
    | .inl i => P.Out i
    | .inr i => Q.Out i

@[inherit_doc] infixl:65 " ⊕ᵢ " => Interface.sum

/-- **The empty interface** (Def 1.2): nothing to ask. -/
@[reducible] def Interface.empty : Interface C where
  Port := PEmpty
  In := PEmpty.elim
  Out := PEmpty.elim

/-! ## Programs -/

/-- **Program** (Def 1.3): a finite program from `A` to `B` asking questions of `P`.
* `ret f` finishes with `f`;
* `call i X pre k` prepares a question for port `i`, keeping `X` aside, and continues with `k` on
  what was kept and the answer;
* `case X L R f k` looks at a register holding a value of `X`, between contexts `L` and `R`, and
  continues with the branch for that value.
The type is inductive, so every program asks finitely many questions. -/
inductive Prog (P : Interface C) : C → C → Type (max u v 1)
  | ret {A B : C} (f : A ⟶ B) : Prog P A B
  | call {A B : C} (i : P.Port) (X : C) (pre : A ⟶ X ⊗ P.In i) (k : Prog P (X ⊗ P.Out i) B) :
      Prog P A B
  | case {A B : C} (X : Type) [Register C X] (L R : C) (f : A ⟶ L ⊗ (reg C X ⊗ R))
      (k : X → Prog P (L ⊗ R) B) : Prog P A B

namespace Prog

variable {P : Interface C}

/-- Do `m` first. -/
def precomp {A' A B : C} (m : A' ⟶ A) : Prog P A B → Prog P A' B
  | ret f => ret (m ≫ f)
  | call i X pre k => call i X (m ≫ pre) k
  | case X L R f k => case X L R (m ≫ f) k

/-- Run `p`, then `q`. -/
def comp {A B D : C} : Prog P A B → Prog P B D → Prog P A D
  | ret f, q => q.precomp f
  | call i X pre k, q => call i X pre (k.comp q)
  | case X L R f k, q => case X L R f (fun x => (k x).comp q)

/-- Carry `E` alongside, untouched, on the left. -/
def whiskerLeft (E : C) {A B : C} : Prog P A B → Prog P (E ⊗ A) (E ⊗ B)
  | ret f => ret (E ◁ f)
  | call i X pre k =>
      call i (E ⊗ X) ((E ◁ pre) ≫ (α_ E X (P.In i)).inv)
        ((whiskerLeft E k).precomp (α_ E X (P.Out i)).hom)
  | case X L R f k =>
      case X (E ⊗ L) R ((E ◁ f) ≫ (α_ E L (reg C X ⊗ R)).inv)
        (fun x => (whiskerLeft E (k x)).precomp (α_ E L R).hom)

/-- A program for the left interface, as a program for the pair. -/
def embedL {P' : Interface C} {A B : C} : Prog P A B → Prog (P ⊕ᵢ P') A B
  | ret f => ret f
  | call i X pre k => call (.inl i) X pre (embedL k)
  | case X L R f k => case X L R f (fun x => embedL (k x))

/-- A program for the right interface, as a program for the pair. -/
def embedR {P' : Interface C} {A B : C} : Prog P' A B → Prog (P ⊕ᵢ P') A B
  | ret f => ret f
  | call i X pre k => call (.inr i) X pre (embedR k)
  | case X L R f k => case X L R f (fun x => embedR (k x))

/-- A program that asks nothing is a morphism. -/
def eval {A B : C} : Prog (Interface.empty (C := C)) A B → (A ⟶ B)
  | ret f => f
  | call i _ _ _ => i.elim
  | case X _ _ f k => Register.case (X := X) f (fun x => eval (k x))

@[simp] theorem eval_ret {A B : C} (f : A ⟶ B) :
    eval (ret f : Prog (Interface.empty (C := C)) A B) = f := rfl

end Prog

/-! ## Resources, and running a program against one -/

/-- **Resource** (Def 2.1): a Mealy machine internal to `C` with one input/output pair per port —
a state, its preparation, and for each port a step that answers the question asked there. -/
structure Resource (P : Interface C) where
  /-- The private memory. -/
  State : C
  /-- State preparation — key generation, for instance. -/
  init : 𝟙_ C ⟶ State
  /-- Answer the question at port `i`, at port `i`. -/
  step : ∀ i, P.In i ⊗ State ⟶ P.Out i ⊗ State

variable {P : Interface C}

/-- **Running** (Def 2.2) a program against a resource, the resource's state alongside on the
right. -/
def run (R : Resource P) : {A B : C} → Prog P A B → (A ⊗ R.State ⟶ B ⊗ R.State)
  | _, _, .ret f => f ▷ R.State
  | _, _, .call i X pre k =>
      (pre ▷ R.State) ≫ (α_ X (P.In i) R.State).hom ≫ (X ◁ R.step i) ≫
        (α_ X (P.Out i) R.State).inv ≫ run R k
  | _, _, @Prog.case _ _ _ _ _ _ X inst L Rc f k =>
      @Register.case C _ _ X inst _ _ _ _
        ((f ▷ R.State) ≫ (α_ L (reg C X ⊗ Rc) R.State).hom ≫ (L ◁ (α_ (reg C X) Rc R.State).hom))
        (fun x => (α_ L Rc R.State).inv ≫ run R (k x))

section run

variable (R : Resource P)

@[simp] theorem run_ret {A B : C} (f : A ⟶ B) : run R (.ret f : Prog P A B) = f ▷ R.State := by
  simp [run]

theorem run_call {A B X : C} (i : P.Port) (pre : A ⟶ X ⊗ P.In i) (k : Prog P (X ⊗ P.Out i) B) :
    run R (.call i X pre k) = (pre ▷ R.State) ≫ (α_ X (P.In i) R.State).hom ≫ (X ◁ R.step i) ≫
      (α_ X (P.Out i) R.State).inv ≫ run R k := rfl

theorem run_precomp {A' A B : C} (m : A' ⟶ A) (p : Prog P A B) :
    run R (p.precomp m) = (m ▷ R.State) ≫ run R p := by
  cases p with
  | ret f => simp [Prog.precomp, run]
  | call i X pre k => simp [Prog.precomp, run]
  | case X L Rc f k => simp [Prog.precomp, run, Register.comp_case]

theorem run_comp {A B D : C} (p : Prog P A B) (q : Prog P B D) :
    run R (p.comp q) = run R p ≫ run R q := by
  induction p with
  | ret f => simp [Prog.comp, run, run_precomp]
  | call i X pre k ih => simp [Prog.comp, run, ih]
  | case X L Rc f k ih => simp [Prog.comp, run, ih, Register.case_comp]

theorem run_whiskerLeft (E : C) {A B : C} (p : Prog P A B) :
    run R (p.whiskerLeft E) =
      (α_ E A R.State).hom ≫ (E ◁ run R p) ≫ (α_ E B R.State).inv := by
  induction p with
  | ret f => simp [Prog.whiskerLeft]
  | call i X pre k ih =>
    simp only [Prog.whiskerLeft, run, run_precomp, ih]
    monoidal
  | case X L Rc f k ih =>
    simp only [Prog.whiskerLeft, run, run_precomp, ih]
    rw [Register.whiskerLeft_case, Register.case_comp, Register.comp_case]
    congr 1
    · monoidal
    · funext x
      monoidal

end run

/-- The left half of a resource on a pair of interfaces. -/
@[reducible] def Resource.restrictL {P' : Interface C} (R : Resource (P ⊕ᵢ P')) : Resource P where
  State := R.State
  init := R.init
  step i := R.step (.inl i)

/-- The right half of a resource on a pair of interfaces. -/
@[reducible] def Resource.restrictR {P' : Interface C} (R : Resource (P ⊕ᵢ P')) : Resource P' where
  State := R.State
  init := R.init
  step i := R.step (.inr i)

@[simp] theorem run_embedL {P' : Interface C} (R : Resource (P ⊕ᵢ P')) {A B : C}
    (p : Prog P A B) : run R p.embedL = run R.restrictL p := by
  induction p with
  | ret f => rfl
  | call i X pre k ih => simp only [Prog.embedL, run]; erw [ih]
  | case X L Rc f k ih => simp only [Prog.embedL, run, ih]

@[simp] theorem run_embedR {P' : Interface C} (R : Resource (P ⊕ᵢ P')) {A B : C}
    (p : Prog P' A B) : run R p.embedR = run R.restrictR p := by
  induction p with
  | ret f => rfl
  | call i X pre k ih => simp only [Prog.embedR, run]; erw [ih]
  | case X L Rc f k ih => simp only [Prog.embedR, run, ih]

/-! ## Programs that ask nothing

A program over `∅` evaluates to a morphism. It is what running it against the trivial resource does,
with the trivial state stripped off; that is how the laws of running transfer to evaluation. -/

/-- The resource with no ports and no memory. -/
@[reducible] def Resource.trivial : Resource (Interface.empty (C := C)) where
  State := 𝟙_ C
  init := 𝟙 _
  step i := i.elim

theorem eval_eq_run {A B : C} (p : Prog (Interface.empty (C := C)) A B) :
    p.eval = (ρ_ A).inv ≫ run Resource.trivial p ≫ (ρ_ B).hom := by
  induction p with
  | ret f => simp
  | call i X pre k ih => exact i.elim
  | case X L Rc f k ih =>
    simp only [Prog.eval, run, ih]
    rw [Register.case_iso_right f (ρ_ Rc).symm, Register.case_comp, Register.comp_case]
    congr 1
    · simp only [Iso.symm_hom]
      monoidal
    · funext x
      simp only [Iso.symm_inv]
      monoidal

theorem eval_precomp {A' A B : C} (m : A' ⟶ A) (p : Prog (Interface.empty (C := C)) A B) :
    (p.precomp m).eval = m ≫ p.eval := by
  simp only [eval_eq_run, run_precomp]
  monoidal

theorem eval_comp {A B D : C} (p : Prog (Interface.empty (C := C)) A B)
    (q : Prog (Interface.empty (C := C)) B D) : (p.comp q).eval = p.eval ≫ q.eval := by
  simp only [eval_eq_run, run_comp]
  simp

theorem eval_whiskerLeft (E : C) {A B : C} (p : Prog (Interface.empty (C := C)) A B) :
    (p.whiskerLeft E).eval = E ◁ p.eval := by
  simp only [eval_eq_run, run_whiskerLeft]
  monoidal

end AC
