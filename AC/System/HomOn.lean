/-
# Simulations up to an invariant

*A proof principle derived from `Resource.Hom`; nothing here is a definition a claim depends on.*

A simulation commutes with every step from *every* state, reachable or not, so two resources that
agree only on the states a run can reach (a simulator that draws lazily, or defers what the parties
did) may have none. A *normaliser* `I` sends every state to a reachable one: preparation is normal,
and a step from a normal state lands on a normal one. A simulation then has to commute only from
normal states. It is two simulations through `R` normalising before every step (`normal`): `I`
itself (`normalSelf`) and `I ≫ h` (`normalHom`). The normaliser is a morphism of `C`, so in a
Kleisli model it may itself draw.
-/
import AC.System.Equiv

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {P : Interface C}

/-- A **simulation of `R` by `S` up to the normaliser `I`**. -/
structure Resource.HomOn (R S : Resource P) where
  /-- The normaliser: a state, made reachable. -/
  I : R.State ⟶ R.State
  /-- The map of states. -/
  h : R.State ⟶ S.State
  init_I : R.init ≫ I = R.init
  /-- A step from a normal state lands on a normal state. -/
  step_I : ∀ i, (P.In i ◁ I) ≫ R.step i ≫ (P.Out i ◁ I) = (P.In i ◁ I) ≫ R.step i
  init : R.init ≫ h = S.init
  /-- From a normal state, every step commutes with the map. -/
  step : ∀ i, (P.In i ◁ I) ≫ R.step i ≫ (P.Out i ◁ h) = (P.In i ◁ (I ≫ h)) ≫ S.step i

namespace Resource.HomOn

variable {R S : Resource P} (H : Resource.HomOn R S)

/-- `R`, normalising before every step. -/
@[reducible] def normal : Resource P where
  State := R.State
  init := R.init
  step i := (P.In i ◁ H.I) ≫ R.step i

/-- The normalised `R` is simulated by `R`, through the normaliser. -/
def normalSelf : Resource.Hom H.normal R where
  h := H.I
  init := H.init_I
  step i := by simp only [Category.assoc]; exact H.step_I i

/-- The normalised `R` is simulated by `S`. -/
def normalHom : Resource.Hom H.normal S where
  h := H.I ≫ H.h
  init := by simp only [← Category.assoc, H.init_I]; exact H.init
  step i := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← Category.assoc (R.step i), ← Category.assoc (P.In i ◁ H.I), H.step_I, Category.assoc,
      H.step, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A simulation up to a normaliser, restricted along a relabelling. -/
def restrict {Q : Interface C} (m : Relabel P Q) : Resource.HomOn (R.restrict m) (S.restrict m) where
  I := H.I
  h := H.h
  init_I := H.init_I
  step_I j := by
    have key : ∀ (a : Q.In j = P.In (m.f j)) (b : Q.Out j = P.Out (m.f j)),
        (Q.In j ◁ H.I) ≫ (eqToHom a ▷ R.State ≫ R.step (m.f j) ≫ eqToHom b.symm ▷ R.State) ≫ (Q.Out j ◁ H.I) =
          (Q.In j ◁ H.I) ≫ (eqToHom a ▷ R.State ≫ R.step (m.f j) ≫ eqToHom b.symm ▷ R.State) := by
      generalize Q.In j = X at *
      generalize Q.Out j = Y at *
      intro a b
      subst a b
      simpa only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id] using H.step_I (m.f j)
    exact key (m.hIn j) (m.hOut j)
  init := H.init
  step j := by
    have key : ∀ (a : Q.In j = P.In (m.f j)) (b : Q.Out j = P.Out (m.f j)),
        (Q.In j ◁ H.I) ≫ (eqToHom a ▷ R.State ≫ R.step (m.f j) ≫ eqToHom b.symm ▷ R.State) ≫ (Q.Out j ◁ H.h) =
          (Q.In j ◁ (H.I ≫ H.h)) ≫ (eqToHom a ▷ S.State ≫ S.step (m.f j) ≫ eqToHom b.symm ▷ S.State) := by
      generalize Q.In j = X at *
      generalize Q.Out j = Y at *
      intro a b
      subst a b
      simpa only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id] using H.step (m.f j)
    exact key (m.hIn j) (m.hOut j)

end Resource.HomOn

variable [SymmetricCategory C] [Model C]

/-- **Simulations up to an invariant are invisible**, to every distinguisher. -/
theorem Resource.HomOn.obs_eq {R S : Resource P} (H : Resource.HomOn R S)
    (D : Converter P Interface.verdict) : (attach D R).obs = (attach D S).obs :=
  (H.normalSelf.under D).obs_eq.symm.trans (H.normalHom.under D).obs_eq

end AC
