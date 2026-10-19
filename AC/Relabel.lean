/-
# Relays: the structure of `⊕` as converters

A **relabelling** `m : Relabel P Q` realises each port of `Q` as a port of `P` asking and answering
the same objects. Its **relay** `Converter.relay m : P ⟶ Q` passes each question at `j` straight to
`m.f j`: no state, no computation. The associator, unitors and braiding of `⊕` are relays of the
evident relabellings (`Relabel.assoc`, …), so the structural maps of the system category are
renamings of ports and nothing else.

Two facts make relays easy to reason about:
* stacking a converter on a relay renames the questions it asks (`relayCompIso`), and putting a relay
  on top of a converter renames the ports it answers (`compRelayIso`);
* relays compose as their relabellings do (`relayRelayIso`), so every coherence law between
  structural maps comes down to an equation between functions on ports.
-/
import AC.Par

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {P P' Q Q' S : Interface C}

/-- A **relabelling**: each port of `Q` is realised by a port of `P` with the same question and
answer. -/
structure Relabel (P Q : Interface C) where
  /-- Which port of `P` realises a port of `Q`. -/
  f : Q.Port → P.Port
  hIn : ∀ j, Q.In j = P.In (f j)
  hOut : ∀ j, Q.Out j = P.Out (f j)

namespace Relabel

omit [Category.{v} C] [MonoidalCategory C] in
@[ext] theorem ext {m m' : Relabel P Q} (h : m.f = m'.f) : m = m' := by
  cases m; cases m'; cases h; rfl

/-- Each port realises itself. -/
@[reducible] def id (P : Interface C) : Relabel P P := ⟨fun j => j, fun _ => rfl, fun _ => rfl⟩

/-- Relabellings compose: a port of `S` is realised in `Q`, and that port in `P`. -/
@[reducible] def comp (m : Relabel P Q) (m' : Relabel Q S) : Relabel P S :=
  ⟨fun k => m.f (m'.f k), fun k => (m'.hIn k).trans (m.hIn _),
    fun k => (m'.hOut k).trans (m.hOut _)⟩

/-- Relabellings side by side. -/
@[reducible] def sum (m : Relabel P Q) (m' : Relabel P' Q') : Relabel (P ⊕ᵢ P') (Q ⊕ᵢ Q') where
  f := Sum.map m.f m'.f
  hIn
    | .inl j => m.hIn j
    | .inr j => m'.hIn j
  hOut
    | .inl j => m.hOut j
    | .inr j => m'.hOut j

/-- The associator of `⊕`. -/
@[reducible] def assoc (P Q S : Interface C) : Relabel ((P ⊕ᵢ Q) ⊕ᵢ S) (P ⊕ᵢ (Q ⊕ᵢ S)) where
  f
    | .inl i => .inl (.inl i)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr k) => .inr k
  hIn
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  hOut
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

/-- The inverse associator of `⊕`. -/
@[reducible] def assocInv (P Q S : Interface C) : Relabel (P ⊕ᵢ (Q ⊕ᵢ S)) ((P ⊕ᵢ Q) ⊕ᵢ S) where
  f
    | .inl (.inl i) => .inl i
    | .inl (.inr j) => .inr (.inl j)
    | .inr k => .inr (.inr k)
  hIn
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  hOut
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl

/-- The left unitor of `⊕`. -/
@[reducible] def leftUnitor (P : Interface C) : Relabel (Interface.empty ⊕ᵢ P) P :=
  ⟨Sum.inr, fun _ => rfl, fun _ => rfl⟩

/-- The inverse left unitor of `⊕`. -/
@[reducible] def leftUnitorInv (P : Interface C) : Relabel P (Interface.empty ⊕ᵢ P) where
  f
    | .inl e => e.elim
    | .inr i => i
  hIn
    | .inl e => e.elim
    | .inr _ => rfl
  hOut
    | .inl e => e.elim
    | .inr _ => rfl

/-- The right unitor of `⊕`. -/
@[reducible] def rightUnitor (P : Interface C) : Relabel (P ⊕ᵢ Interface.empty) P :=
  ⟨Sum.inl, fun _ => rfl, fun _ => rfl⟩

/-- The inverse right unitor of `⊕`. -/
@[reducible] def rightUnitorInv (P : Interface C) : Relabel P (P ⊕ᵢ Interface.empty) where
  f
    | .inl i => i
    | .inr e => e.elim
  hIn
    | .inl _ => rfl
    | .inr e => e.elim
  hOut
    | .inl _ => rfl
    | .inr e => e.elim

/-- The braiding of `⊕`. -/
@[reducible] def braid (P Q : Interface C) : Relabel (P ⊕ᵢ Q) (Q ⊕ᵢ P) where
  f
    | .inl j => .inr j
    | .inr i => .inl i
  hIn
    | .inl _ => rfl
    | .inr _ => rfl
  hOut
    | .inl _ => rfl
    | .inr _ => rfl

end Relabel

/-! ## Renaming programs and restricting resources -/

/-- Rename the questions a program asks of `Q` to the ports of `P` realising them. -/
def Prog.rename (m : Relabel P Q) {A B : C} : Prog Q A B → Prog P A B
  | .ret f => .ret f
  | .call j X pre k =>
      .call (m.f j) X (pre ≫ (X ◁ eqToHom (m.hIn j)))
        ((Prog.rename m k).precomp (X ◁ eqToHom (m.hOut j).symm))
  | @Prog.case _ _ _ _ _ _ X inst L R f k =>
      @Prog.case _ _ _ _ _ _ X inst L R f (fun x => Prog.rename m (k x))

/-- A resource on `P`, seen through the ports of `Q` that `m` realises. -/
def Resource.restrict (m : Relabel P Q) (R : Resource P) : Resource Q where
  State := R.State
  init := R.init
  step j := (eqToHom (m.hIn j) ▷ R.State) ≫ R.step (m.f j) ≫ (eqToHom (m.hOut j).symm ▷ R.State)

@[simp] theorem Resource.restrict_State (m : Relabel P Q) (R : Resource P) :
    (R.restrict m).State = R.State := rfl

@[simp] theorem Resource.restrict_init (m : Relabel P Q) (R : Resource P) :
    (R.restrict m).init = R.init := rfl

@[simp] theorem Resource.restrict_step (m : Relabel P Q) (R : Resource P) (j : Q.Port) :
    (R.restrict m).step j =
      (eqToHom (m.hIn j) ▷ R.State) ≫ R.step (m.f j) ≫ (eqToHom (m.hOut j).symm ▷ R.State) := rfl

@[simp] theorem run_rename (m : Relabel P Q) (R : Resource P) {A B : C} (p : Prog Q A B) :
    run R (p.rename m) = run (R.restrict m) p := by
  induction p with
  | ret f => rfl
  | call j X pre k ih =>
    simp only [Prog.rename, run, run_precomp, ih, Resource.restrict_step, Resource.restrict_State]
    monoidal
  | case X L Rc f k ih => simp only [Prog.rename, run, ih, Resource.restrict_State]

/-- Restricting along a composite is restricting twice. -/
def Resource.restrictCompIso (m : Relabel P Q) (m' : Relabel Q S) (R : Resource P) :
    Resource.Iso (R.restrict (m.comp m')) ((R.restrict m).restrict m') where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  step k := by simp

/-- Restricting along the identity changes nothing. -/
def Resource.restrictIdIso (R : Resource P) : Resource.Iso (R.restrict (Relabel.id P)) R where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  step k := by simp

/-! ## Relays -/

/-- The **relay** of a relabelling: pass the question at `j` to `m.f j`, and its answer back. -/
@[reducible] def Converter.relay (m : Relabel P Q) : Converter P Q where
  State := 𝟙_ C
  init := 𝟙 _
  answer j := .call (m.f j) (𝟙_ C) ((ρ_ (Q.In j)).hom ≫ eqToHom (m.hIn j) ≫ (λ_ _).inv)
    (.ret ((λ_ _).hom ≫ eqToHom (m.hOut j).symm ≫ (ρ_ (Q.Out j)).inv))

/-- Attaching a relay is restricting. -/
def attachRelayIso (m : Relabel P Q) (R : Resource P) :
    Resource.Iso (attach (Converter.relay m) R) (R.restrict m) where
  e := λ_ R.State
  init := by simp [attach]
  step j := by
    simp only [attach, Converter.relay, run, Resource.restrict_step]
    monoidal

/-- **Putting a relay on top renames the ports a converter answers.** -/
@[reducible] def Converter.relabelOut (α : Converter P Q) (m : Relabel Q S) : Converter P S where
  State := α.State
  init := α.init
  answer k := ((α.answer (m.f k)).precomp (eqToHom (m.hIn k) ▷ α.State)).comp
    (.ret (eqToHom (m.hOut k).symm ▷ α.State))

/-- **Stacking on a relay renames the questions a converter asks.** -/
@[reducible] def Converter.relabelIn (m : Relabel P Q) (α : Converter Q S) : Converter P S where
  State := α.State
  init := α.init
  answer k := (α.answer k).rename m

def compRelayIso (α : Converter P Q) (m : Relabel Q S) :
    Converter.Iso (α.comp (Converter.relay m)) (α.relabelOut m) where
  e := λ_ α.State
  init := by simp
  answer R k := by
    rw [run_comp_answer]
    simp only [Converter.relay, run, run_comp, run_precomp]
    monoidal

def relayCompIso (m : Relabel P Q) (α : Converter Q S) :
    Converter.Iso ((Converter.relay m).comp α) (α.relabelIn m) where
  e := ρ_ α.State
  init := by monoidal
  answer R k := by
    rw [run_comp_answer, run_iso' (attachRelayIso m R)]
    simp only [attachRelayIso, run_rename]
    monoidal

end AC
