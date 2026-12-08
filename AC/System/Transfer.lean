/-
# Every register is read through any other

*A proof principle derived from the register laws; nothing here is a definition a claim depends on.*

A distinguisher's program may branch with any `Register C X` instance, not only the model's own. The laws
make them all the same: one instance's `case` is another's, after the value is copied across
(`case_eq_transfer`). So a model may reason about every program's branches through its own registers.
-/
import AC.System.Defs
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : Type}

/-- The value of an `I`-register written into a `J`-register, both contexts kept. -/
def Register.transfer (I J : Register C X) (L R : C) :
    L ⊗ (I.obj ⊗ R) ⟶ L ⊗ (J.obj ⊗ R) :=
  I.case (𝟙 _) fun x => L ◁ ((λ_ R).inv ≫ (J.point x ▷ R))

/-- **One register's `case` is another's**, after the value is transferred. -/
theorem Register.case_eq_transfer (I J : Register C X) {A L R D : C} (f : A ⟶ L ⊗ (I.obj ⊗ R))
    (g : X → (L ⊗ R ⟶ D)) : I.case f g = J.case (f ≫ Register.transfer I J L R) g := by
  rw [← J.comp_case, ← Category.comp_id (Register.transfer I J L R), ← J.comp_case, Register.transfer,
    I.case_comp]
  simp only [J.comp_case, Category.comp_id, J.case_point]
  rw [I.comp_case, Category.comp_id]

/-- A transfer with a bystander on the right is the transfer beside it. -/
theorem Register.transfer_whiskerRight (I J : Register C X) {A L R : C} (S : C)
    (f : A ⟶ L ⊗ (I.obj ⊗ R)) :
    (f ▷ S) ≫ (α_ L (I.obj ⊗ R) S).hom ≫ (L ◁ (α_ I.obj R S).hom) ≫ Register.transfer I J L (R ⊗ S) =
      ((f ≫ Register.transfer I J L R) ▷ S) ≫ (α_ L (J.obj ⊗ R) S).hom ≫ (L ◁ (α_ J.obj R S).hom) := by
  rw [Register.transfer, Register.transfer, MonoidalCategory.comp_whiskerRight, Category.assoc,
    I.case_whiskerRight, I.case_comp]
  simp only [I.comp_case, Category.comp_id, id_whiskerRight, Category.id_comp]
  congr 1
  funext x
  monoidal

/-- **A program's branch, run, is read through any register**: the branch on the program's own register is a
branch on `J`'s, the value transferred first and the resource's state a bystander. -/
theorem run_case_eq_transfer {P : Interface C} (R : Resource P) {A B L Rc : C} (I J : Register C X)
    (f : A ⟶ L ⊗ (I.obj ⊗ Rc)) (k : X → Prog P (L ⊗ Rc) B) :
    run R (@Prog.case C _ _ P A B X I L Rc f k) =
      J.case (((f ≫ Register.transfer I J L Rc) ▷ R.State) ≫ (α_ L (J.obj ⊗ Rc) R.State).hom ≫
        (L ◁ (α_ J.obj Rc R.State).hom)) (fun x => (α_ L Rc R.State).inv ≫ run R (k x)) := by
  rw [run, Register.case_eq_transfer I J, Category.assoc, Category.assoc, Register.transfer_whiskerRight]

end AC
