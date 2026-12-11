/-
# §2 Converters

*The definitions used here are in `AC/System/Defs.lean`; this file is their theory.*

A **converter** (Def 2.3) with inside `P` and outside `Q` is a Mealy machine whose steps are not
morphisms of `C` but finite programs over `P`: a state, its preparation, and for each outside port a
program over the inside that answers it.

* `attach α R` runs `α` on top of a resource `R`: the state is the pair, and each question `α`'s
  program asks is answered by `R`.
* `α.comp β` stacks `β` on top of `α` (Def 2.4): `β`'s programs, with `α`'s substituted for every
  question they ask (`subst`).
* `Converter.id` relays every question.

**Resources are converters out of `∅`.** A converter `∅ → P` answers by programs that ask nothing,
which evaluate to morphisms: it *is* a resource on `P` (`Converter.toRes`, `Resource.toConv`), and
stacking a converter on it is attaching it (`toRes_comp`). In the system category of `AC/Sys.lean` a
resource is therefore just a morphism out of the unit.
-/
import AC.System.Prog

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {P Q S U : Interface C}

/-- `αR`: attach `α` to `R`. The state is the pair; an outside question runs `α`'s program, and each
question that program asks is answered by `R`. The resource's state is prepared first. -/
@[reducible] def attach (α : Converter P Q) (R : Resource P) : Resource Q where
  State := α.State ⊗ R.State
  init := (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ R.init) ≫ (α.init ▷ R.State)
  step j := (α_ (Q.In j) α.State R.State).inv ≫ run R (α.answer j) ≫
    (α_ (Q.Out j) α.State R.State).hom

theorem attach_step (α : Converter P Q) (R : Resource P) (j : Q.Port) :
    (attach α R).step j = (α_ (Q.In j) α.State R.State).inv ≫ run R (α.answer j) ≫
      (α_ (Q.Out j) α.State R.State).hom := rfl

/-- **Absorption, for programs.** Running a program with `α`'s answers substituted in, against `R`,
is running the original program against `α` attached to `R`. -/
theorem run_subst (α : Converter P Q) (R : Resource P) {A B : C} (p : Prog Q A B) :
    run R (subst α.answer p) =
      (α_ A α.State R.State).hom ≫ run (attach α R) p ≫ (α_ B α.State R.State).inv := by
  induction p with
  | ret f => simp [subst, attach]
  | call j X pre k ih =>
    simp only [subst, run, run_comp, run_precomp, run_whiskerLeft, ih, attach]
    monoidal
  | case X L Rc f k ih =>
    simp only [subst, run, run_precomp, ih]
    simp only [attach]
    rw [Register.case_comp, Register.comp_case,
      Register.case_iso_right _ (α_ Rc α.State R.State)]
    congr 1
    · monoidal
    · funext x
      monoidal

/-! ## Stacking, and the identity -/

/-- Running a stack's answer is running the top layer's answer against the bottom layer attached. -/
theorem run_comp_answer (α : Converter P Q) (β : Converter Q S) (R : Resource P) (k : S.Port) :
    run R ((α.comp β).answer k) =
      ((α_ (S.In k) β.State α.State).inv ▷ R.State) ≫ (α_ (S.In k ⊗ β.State) α.State R.State).hom ≫
        run (attach α R) (β.answer k) ≫ (α_ (S.Out k ⊗ β.State) α.State R.State).inv ≫
          ((α_ (S.Out k) β.State α.State).hom ▷ R.State) := by
  simp only [Converter.comp, run_comp, run_precomp, run_subst, run_ret]
  simp only [Category.assoc]

/-! ## Projections, as equations

The composites are reducible, so `simp` reduces a projection of one (`(α.comp β).answer k`) to its
field before a lemma about the projection can match. `ac_unfold` (`AC.System.Unfold`) keeps
projections (`proj := false`) and rewrites them with these instead. -/

theorem comp_answer (α : Converter P Q) (β : Converter Q S) (k : S.Port) :
    (α.comp β).answer k = ((subst α.answer (β.answer k)).precomp
      (α_ (S.In k) β.State α.State).inv).comp (.ret (α_ (S.Out k) β.State α.State).hom) := rfl

theorem toRes_step (W : Converter (Interface.empty (C := C)) Q) (i : Q.Port) :
    W.toRes.step i = (W.answer i).eval := rfl

/-! ## Resources are converters out of `∅` -/

/-- A resource, as a converter out of `∅`: each step is a program that asks nothing. -/
@[reducible] def Resource.toConv (R : Resource P) : Converter (Interface.empty (C := C)) P where
  State := R.State
  init := R.init
  answer i := .ret (R.step i)

@[simp] theorem Resource.toConv_toRes (R : Resource P) : R.toConv.toRes = R := rfl

theorem toConv_answer (R : Resource P) (i : P.Port) : R.toConv.answer i = .ret (R.step i) := rfl

/-- Substituting a resource's programs and evaluating is running against the resource. -/
theorem eval_subst (W : Converter (Interface.empty (C := C)) Q) {A B : C} (p : Prog Q A B) :
    (subst W.answer p).eval = run W.toRes p := by
  induction p with
  | ret f => rfl
  | call j X pre k ih =>
    simp only [subst, eval_comp, eval_precomp, eval_whiskerLeft, ih, run, Category.assoc]
  | case X L Rc f k ih =>
    simp only [subst, Prog.eval, eval_precomp, ih, run]

/-- **Stacking a converter on a resource is attaching it.** -/
theorem toRes_comp (W : Converter (Interface.empty (C := C)) P) (α : Converter P Q) :
    (W.comp α).toRes = attach α W.toRes := by
  simp only [Converter.toRes, attach, Converter.comp]
  congr 1
  funext k
  simp [eval_comp, eval_precomp, eval_subst]

end AC
