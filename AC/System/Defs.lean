/-
# §1–3 Systems: definitions

The definitions of the system layer, and nothing else; their theory is in the other files of
`AC/System/`.

* An **interface** (Def 1.1) is a set of ports, each with a question and an answer object of `C`.
  Interfaces sit side by side (`⊕ᵢ`, Def 1.2); `∅` has no ports.
* A **program** (Def 1.3) from `A` to `B` over `P` is a finite tree of questions to `P` and looks at
  registers.
* A **resource** (Def 2.1) is a Mealy machine internal to `C`, its state threaded linearly — never
  copied — which is what makes the definition meaningful for quantum systems. `run` (Def 2.2) runs
  a program against it.
* A **converter** (Def 2.3) is a Mealy machine whose steps are programs over its inside; converters
  stack (Def 2.4), and a converter out of `∅` is a resource. A **simulation** (Def 2.5) is a map of
  states commuting with everything.
* **Side by side**: `α ▷ P'`, `Q ◁ β`, `α ‖ β`. **Relays** forward questions along a relabelling of
  ports.
* **Observation** (Def 3.1), **distance** (Def 3.5), and **contextual equivalence** `≈` (Def 3.2).

**Conventions.** A machine's state sits on the **right** of whatever it is working on; a program's
leftover data sits on the **left** of the question it asks; a register is looked at **between** a left
and a right context. With these choices running needs no braiding: every rearrangement is an
associator.
-/
import AC.Model
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v u

namespace AC

open CategoryTheory MonoidalCategory BraidedCategory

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

end Prog

/-! ## Resources -/

/-- **Resource** (Def 2.1): a Mealy machine internal to `C` with one input/output pair per port —
a state, its preparation, and for each port a step that answers the question asked there. -/
structure Resource (P : Interface C) where
  /-- The private memory. -/
  State : C
  /-- State preparation — key generation, for instance. -/
  init : 𝟙_ C ⟶ State
  /-- Answer the question at port `i`, at port `i`. -/
  step : ∀ i, P.In i ⊗ State ⟶ P.Out i ⊗ State

section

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

end

/-! ## Converters and simulations -/

section

variable {P Q S : Interface C}

/-- **Converter** (Def 2.3) with inside face `P` and outside face `Q`: a state, its preparation, and
for each outside question a finite program over the inside that answers it. -/
structure Converter (P Q : Interface C) where
  /-- The converter's own memory. -/
  State : C
  /-- State preparation, up front — a protocol's keys, a simulator's own. -/
  init : 𝟙_ C ⟶ State
  /-- Answer the outside question at port `j` by asking the inside. -/
  answer : ∀ j, Prog P (Q.In j ⊗ State) (Q.Out j ⊗ State)

/-- Substitute the programs `σ` for the questions a program asks of `Q`, threading their state `T`
alongside on the right. -/
def subst {T : C} (σ : ∀ j, Prog P (Q.In j ⊗ T) (Q.Out j ⊗ T)) :
    {A B : C} → Prog Q A B → Prog P (A ⊗ T) (B ⊗ T)
  | _, _, .ret f => .ret (f ▷ T)
  | _, _, .call j X pre k =>
      (((σ j).whiskerLeft X).precomp ((pre ▷ T) ≫ (α_ X (Q.In j) T).hom)).comp
        ((subst σ k).precomp (α_ X (Q.Out j) T).inv)
  | _, _, @Prog.case _ _ _ _ _ _ X inst L R f k =>
      @Prog.case _ _ _ _ _ _ X inst L (R ⊗ T)
        ((f ▷ T) ≫ (α_ L (reg C X ⊗ R) T).hom ≫ (L ◁ (α_ (reg C X) R T).hom))
        (fun x => (subst σ (k x)).precomp (α_ L R T).inv)

/-- The identity converter: pass every question straight through. -/
@[reducible] def Converter.id (P : Interface C) : Converter P P where
  State := 𝟙_ C
  init := 𝟙 _
  answer i := .call i (𝟙_ C) ((ρ_ (P.In i)).hom ≫ (λ_ (P.In i)).inv)
    (.ret ((λ_ (P.Out i)).hom ≫ (ρ_ (P.Out i)).inv))

/-- **Stacking** (Def 2.4): `β` on top of `α`, `α`'s outside face becoming `β`'s inside face. `α`'s
state is prepared first, as it is when `β` is attached to `α` attached to a resource. -/
@[reducible] def Converter.comp (α : Converter P Q) (β : Converter Q S) : Converter P S where
  State := β.State ⊗ α.State
  init := (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ α.init) ≫ (β.init ▷ α.State)
  answer k := ((subst α.answer (β.answer k)).precomp (α_ (S.In k) β.State α.State).inv).comp
    (.ret (α_ (S.Out k) β.State α.State).hom)

/-- A converter out of `∅`, read as the resource it is: its programs ask nothing. -/
@[reducible] def Converter.toRes (W : Converter (Interface.empty (C := C)) P) : Resource P where
  State := W.State
  init := W.init
  step i := (W.answer i).eval

/-- A **simulation** of converter `α` by `β` (Def 2.5): a map of states that commutes with
preparation and with every answer, whatever resource the answer runs against. -/
structure Converter.Hom (α β : Converter P Q) where
  h : α.State ⟶ β.State
  init : α.init ≫ h = β.init
  answer : ∀ (R : Resource P) (j : Q.Port), run R (α.answer j) ≫ ((Q.Out j ◁ h) ▷ R.State) =
    ((Q.In j ◁ h) ▷ R.State) ≫ run R (β.answer j)

/-- A **state correspondence** between converters: an invertible simulation. -/
structure Converter.Iso (α β : Converter P Q) where
  e : α.State ≅ β.State
  init : α.init ≫ e.hom = β.init
  answer : ∀ (R : Resource P) (j : Q.Port), run R (α.answer j) ≫ ((Q.Out j ◁ e.hom) ▷ R.State) =
    ((Q.In j ◁ e.hom) ▷ R.State) ≫ run R (β.answer j)

end

/-! ## Side by side -/

section braided

variable [BraidedCategory C] {P P' Q Q' : Interface C}

/-- Pass the question at `i` straight through, carrying `T` past it. -/
def Prog.pass (i : P.Port) (T : C) : Prog P (P.In i ⊗ T) (P.Out i ⊗ T) :=
  .call i T (β_ (P.In i) T).hom (.ret (β_ (P.Out i) T).inv)

/-- `α` on the left half; questions on the right half pass straight through. -/
@[reducible] def Converter.parL (α : Converter P Q) (P' : Interface C) :
    Converter (P ⊕ᵢ P') (Q ⊕ᵢ P') where
  State := α.State
  init := α.init
  answer
    | .inl j => (α.answer j).embedL
    | .inr i => Prog.pass (P := P ⊕ᵢ P') (.inr i) α.State

/-- `β` on the right half; questions on the left half pass straight through. -/
@[reducible] def Converter.parR (Q : Interface C) (β : Converter P' Q') :
    Converter (Q ⊕ᵢ P') (Q ⊕ᵢ Q') where
  State := β.State
  init := β.init
  answer
    | .inl j => Prog.pass (P := Q ⊕ᵢ P') (.inl j) β.State
    | .inr i => (β.answer i).embedR

/-- **Side by side.** -/
@[reducible] def Converter.par (α : Converter P Q) (β : Converter P' Q') :
    Converter (P ⊕ᵢ P') (Q ⊕ᵢ Q') :=
  (α.parL P').comp (Converter.parR Q β)

end braided

/-! ## Relays -/

section

variable {P Q : Interface C}

/-- A **relabelling**: each port of `Q` is realised by a port of `P` with the same question and
answer. -/
structure Relabel (P Q : Interface C) where
  /-- Which port of `P` realises a port of `Q`. -/
  f : Q.Port → P.Port
  hIn : ∀ j, Q.In j = P.In (f j)
  hOut : ∀ j, Q.Out j = P.Out (f j)

/-- The **relay** of a relabelling: pass the question at `j` to `m.f j`, and its answer back. -/
@[reducible] def Converter.relay (m : Relabel P Q) : Converter P Q where
  State := 𝟙_ C
  init := 𝟙 _
  answer j := .call (m.f j) (𝟙_ C) ((ρ_ (Q.In j)).hom ≫ eqToHom (m.hIn j) ≫ (λ_ _).inv)
    (.ret ((λ_ _).hom ≫ eqToHom (m.hOut j).symm ≫ (ρ_ (Q.Out j)).inv))

end

/-! ## Observation, distance, contextual equivalence -/

section closed

variable [SymmetricCategory C] [Model C] {P Q : Interface C}

/-- **The verdict interface** (Def 3.1): one port, asked with nothing, answering a verdict. -/
@[reducible] def Interface.verdict : Interface C where
  Port := Unit
  In _ := 𝟙_ C
  Out _ := reg C Bool

/-- The probability that a closed machine says `true`: prepare its state, ask its one question,
discard the state, read the verdict. -/
noncomputable def Resource.obs (R : Resource (Interface.verdict (C := C))) : ℝ :=
  Accept.prob ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ R.init) ≫ R.step () ≫
    (reg C Bool ◁ Affine.discard R.State) ≫ (ρ_ (reg C Bool)).hom)

/-- **Observation** (Def 3.1) of a closed system `W : ∅ → V`. -/
noncomputable def obs (W : Converter (Interface.empty (C := C)) Interface.verdict) : ℝ := W.toRes.obs

/-- **Distance** (Def 3.5): how well the distinguisher `D` tells `W` from `W'`. -/
noncomputable def dist (D : Converter P Interface.verdict) (W W' : Converter (Interface.empty (C := C)) P) : ℝ :=
  |obs (W.comp D) - obs (W'.comp D)|

/-- **Contextual equivalence** (Def 3.2): no closed context — a resource `W` underneath, a
distinguisher `D` on top, and a side interface `X` beside the hole — tells `α` from `β`. -/
def Converter.Equiv (α β : Converter P Q) : Prop :=
  ∀ (X : Interface C) (W : Converter (Interface.empty (C := C)) (P ⊕ᵢ X))
    (D : Converter (Q ⊕ᵢ X) Interface.verdict),
    obs ((W.comp (α.parL X)).comp D) = obs ((W.comp (β.parL X)).comp D)

instance Converter.setoid (P Q : Interface C) : Setoid (Converter P Q) where
  r := Converter.Equiv
  iseqv := ⟨fun _ _ _ _ => rfl, fun h X W D => (h X W D).symm,
    fun h₁ h₂ X W D => (h₁ X W D).trans (h₂ X W D)⟩

end closed

end AC
