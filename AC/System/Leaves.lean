/-
# A claim's simulation, from its leaves

A claim `[R] -[π]-> F` with simulator `σ` asks for a simulation of `attach (parR HF σ) F` by `attach (π.parL ER) R`.
Both are resources on a sum of the honest and the adversary interface, and their steps at the two halves
are different programs, so a simulation is a map of states that commutes at each half. Written out in
the worlds, the two halves share a frame of associators and unit states that grows with the layers.

`Resource.Hom.ofLeaves` splits it once: a simulation of the honest half (the adversary's converter
`σ` is a bystander) and one of the adversary's half (`π` is a bystander) with the same map of
states give the simulation of the worlds. Each leaf is a `Resource.Hom` between small resources, the
core's own notion, and `ac-core`'s isomorphisms (`parLRestrictL`, …, all with the identity as the map
of states) do the rest.
-/
import AC.System.Equiv

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- **A simulation of a sum, from a simulation of each half** with the same map of states. -/
def Resource.Hom.ofRestrict {P P' : Interface C} {R S : Resource (P ⊕ᵢ P')}
    (HL : Resource.Hom R.restrictL S.restrictL) (HE : Resource.Hom R.restrictR S.restrictR)
    (hh : HL.h = HE.h) : Resource.Hom R S where
  h := HL.h
  init := HL.init
  step
    | .inl j => HL.step j
    | .inr i => by rw [hh]; exact HE.step i

variable {HF EF HR ER : Interface C}

/-- **A claim's simulation, from its leaves**: of the honest half, with `σ` a bystander, and of the
adversary's, with `π` a bystander, with the same map of states. -/
def Resource.Hom.ofLeaves {F : Resource (HF ⊕ᵢ EF)} {R : Resource (HR ⊕ᵢ ER)}
    {π : Converter HR HF} {σ : Converter EF ER}
    (HL : Resource.Hom (attach (Converter.carry HF σ.State σ.init) F.restrictL)
      (attach π R.restrictL))
    (HE : Resource.Hom (attach σ F.restrictR)
      (attach (Converter.carry ER π.State π.init) R.restrictR))
    (hh : HL.h = HE.h) :
    Resource.Hom (attach (Converter.parR HF σ) F) (attach (π.parL ER) R) :=
  Resource.Hom.ofRestrict
    (((parRRestrictL σ F).toHom.comp HL).comp (parLRestrictL π R).symm.toHom)
    (((parRRestrictR σ F).toHom.comp HE).comp (parLRestrictR π R).symm.toHom)
    (by simp [Resource.Hom.comp, parRRestrictL, parRRestrictR, parLRestrictL, parLRestrictR, Resource.Iso.toHom, Resource.Iso.symm, hh])

/-! ## One level down: converters side by side -/

variable {P₁ P₂ Q₁ Q₂ : Interface C}

/-- An isomorphism of resources on a sum, seen from the left half. -/
def Resource.Iso.restrictL {R S : Resource (P₁ ⊕ᵢ P₂)} (h : Resource.Iso R S) :
    Resource.Iso R.restrictL S.restrictL where
  e := h.e
  init := h.init
  step i := h.step (.inl i)

/-- An isomorphism of resources on a sum, seen from the right half. -/
def Resource.Iso.restrictR {R S : Resource (P₁ ⊕ᵢ P₂)} (h : Resource.Iso R S) :
    Resource.Iso R.restrictR S.restrictR where
  e := h.e
  init := h.init
  step i := h.step (.inr i)

section par

variable (α : Converter P₁ Q₁) (β : Converter P₂ Q₂) (X : Resource (P₁ ⊕ᵢ P₂))

/-- `α ‖ β` on `X`, seen from the left half: `α` on the left half of `X`, with `β` a bystander. -/
def parLeftIso : Resource.Iso (attach (α.par β) X).restrictL
    (attach (Converter.carry Q₁ β.State β.init) (attach α X.restrictL)) :=
  (attachCompIso (α.parL P₂) (Converter.parR Q₁ β) X).restrictL.trans
    ((parRRestrictL β (attach (α.parL P₂) X)).trans
      (Resource.Iso.under _ (parLRestrictL α X)))

/-- `α ‖ β` on `X`, seen from the right half: `β` on the right half of `X`, with `α` a bystander. -/
def parRightIso : Resource.Iso (attach (α.par β) X).restrictR
    (attach β (attach (Converter.carry P₂ α.State α.init) X.restrictR)) :=
  (attachCompIso (α.parL P₂) (Converter.parR Q₁ β) X).restrictR.trans
    ((parRRestrictR β (attach (α.parL P₂) X)).trans
      (Resource.Iso.under _ (parLRestrictR α X)))

/-- **A simulation by two converters side by side, from a leaf for each**: for the left one the right one
is a bystander, and the other way round; the maps of states agree through the isomorphisms. -/
def Resource.Hom.ofPar {G : Resource (Q₁ ⊕ᵢ Q₂)}
    (HA : Resource.Hom G.restrictL (attach (Converter.carry Q₁ β.State β.init) (attach α X.restrictL)))
    (HB : Resource.Hom G.restrictR (attach β (attach (Converter.carry P₂ α.State α.init) X.restrictR)))
    (hh : HA.h ≫ (parLeftIso α β X).symm.e.hom = HB.h ≫ (parRightIso α β X).symm.e.hom) :
    Resource.Hom G (attach (α.par β) X) :=
  Resource.Hom.ofRestrict (HA.comp (parLeftIso α β X).symm.toHom)
    (HB.comp (parRightIso α β X).symm.toHom) (by simpa [Resource.Hom.comp, Resource.Iso.toHom] using hh)

end par

/-! ## Relays that rename nothing

The language's relays between the hybrid sum `(I.sum J).iface` and the core's sum `I.iface ⊕ᵢ J.iface` send every
port to itself, so a resource restricted along one and back is the resource: `restrictRoundIso`. -/

section relay

variable {P Q S : Interface C}

/-- `R.restrict m`, reducible: a proof sees its state as `R`'s, and its step at a port as `R`'s at the
port `m` names, without unfolding. Leaves are stated with it. -/
@[reducible] def Resource.relabel (m : Relabel P Q) (R : Resource P) : Resource Q where
  State := R.State
  init := R.init
  step j := (eqToHom (m.hIn j) ▷ R.State) ≫ R.step (m.f j) ≫ (eqToHom (m.hOut j).symm ▷ R.State)

/-- Restricting is relabelling. -/
def restrictRelabelIso (m : Relabel P Q) (R : Resource P) :
    Resource.Iso (R.restrict m) (R.relabel m) where
  e := Iso.refl _
  init := by simp
  step j := by simp

/-- An isomorphism of resources, restricted along a relabelling (as `Resource.Hom.restrict`). -/
def Resource.Iso.restrict {R S : Resource P} (h : Resource.Iso R S) (m : Relabel P Q) :
    Resource.Iso (R.restrict m) (S.restrict m) where
  e := h.e
  init := h.init
  step j := by
    have key : ∀ (a : Q.In j = P.In (m.f j)) (b : Q.Out j = P.Out (m.f j)),
        (eqToHom a ▷ R.State ≫ R.step (m.f j) ≫ eqToHom b.symm ▷ R.State) ≫ Q.Out j ◁ h.e.hom =
          Q.In j ◁ h.e.hom ≫ (eqToHom a ▷ S.State ≫ S.step (m.f j) ≫ eqToHom b.symm ▷ S.State) := by
      intro a b
      simp only [Category.assoc]
      rw [← whisker_exchange, reassoc_of% h.step (m.f j), ← whisker_exchange_assoc]
    exact key (m.hIn j) (m.hOut j)

/-- An isomorphism of resources, relabelled. -/
def Resource.Iso.relabel {R S : Resource P} (h : Resource.Iso R S) (m : Relabel P Q) :
    Resource.Iso (R.relabel m) (S.relabel m) :=
  ((restrictRelabelIso m R).symm.trans (h.restrict m)).trans (restrictRelabelIso m S)

/-- Restricting along `m'` and then back along `m` changes nothing, when `m' ∘ m` is the identity on ports. -/
def restrictRoundIso (m : Relabel P Q) (m' : Relabel Q P) (hm : ∀ j : Q.Port, m'.f (m.f j) = j)
    (G : Resource Q) : Resource.Iso ((G.restrict m').restrict m) G where
  e := Iso.refl _
  init := by simp
  step j := by
    have key : ∀ (k : Q.Port) (hk : k = j) (a : Q.In j ⊗ G.State = Q.In k ⊗ G.State)
        (b : Q.Out k ⊗ G.State = Q.Out j ⊗ G.State),
        eqToHom a ≫ G.step k ≫ eqToHom b = G.step j := by
      intro k hk a b
      subst hk
      simp
    have := key _ (hm j)
    simp only [Resource.restrict_step, Resource.restrict_State, eqToHom_whiskerRight] at this ⊢
    simpa using this _ _

/-- A simulation is a simulation of the resources restricted along a relabelling. -/
def Resource.Hom.restrict {R S : Resource P} (H : Resource.Hom R S) (m : Relabel P Q) :
    Resource.Hom (R.restrict m) (S.restrict m) where
  h := H.h
  init := H.init
  step j := by
    have key : ∀ (a : Q.In j = P.In (m.f j)) (b : Q.Out j = P.Out (m.f j)),
        (eqToHom a ▷ R.State ≫ R.step (m.f j) ≫ eqToHom b.symm ▷ R.State) ≫ Q.Out j ◁ H.h =
          Q.In j ◁ H.h ≫ (eqToHom a ▷ S.State ≫ S.step (m.f j) ≫ eqToHom b.symm ▷ S.State) := by
      intro a b
      simp only [Category.assoc]
      rw [← whisker_exchange, reassoc_of% H.step (m.f j), ← whisker_exchange_assoc]
    exact key (m.hIn j) (m.hOut j)

/-- **A simulation of a resource by a relabelled one**, from a simulation of the resource relabelled back,
when the two relabellings are inverse on ports. -/
def Resource.Hom.ofRound {G : Resource Q} {V : Resource P} (m : Relabel P Q) (m' : Relabel Q P)
    (hm : ∀ j : Q.Port, m'.f (m.f j) = j) (H : Resource.Hom (G.restrict m') V) :
    Resource.Hom G (V.restrict m) :=
  (restrictRoundIso m m' hm G).symm.toHom.comp (H.restrict m)

variable {T : Interface C}

/-- A converter between two relays, attached: the converter on the resource relabelled, relabelled. -/
def relayWrapIso (m₁ : Relabel P Q) (Z : Converter Q S) (m₂ : Relabel S T) (X : Resource P) :
    Resource.Iso (attach ((Converter.relay m₁).comp (Z.comp (Converter.relay m₂))) X)
      ((attach Z (X.restrict m₁)).restrict m₂) :=
  (attachCompIso (Converter.relay m₁) (Z.comp (Converter.relay m₂)) X).trans
    ((attachCompIso Z (Converter.relay m₂) (attach (Converter.relay m₁) X)).trans
      ((attachRelayIso m₂ _).trans
        (Resource.Iso.restrict (Resource.Iso.under Z (attachRelayIso m₁ X)) m₂)))

/-- **A simulation by a converter between two relays**, from one by the converter on the relabelled resource,
the second relabelling having an inverse on ports. -/
def Resource.Hom.ofWrap {G : Resource T} {X : Resource P} (m₁ : Relabel P Q) (Z : Converter Q S)
    (m₂ : Relabel S T) (m₂' : Relabel T S) (hm : ∀ j : T.Port, m₂'.f (m₂.f j) = j)
    (H : Resource.Hom (G.relabel m₂') (attach Z (X.relabel m₁))) :
    Resource.Hom G (attach ((Converter.relay m₁).comp (Z.comp (Converter.relay m₂))) X) :=
  (Resource.Hom.ofRound m₂ m₂' hm (((restrictRelabelIso m₂' G).toHom.comp H).comp
    (Resource.Iso.under Z (restrictRelabelIso m₁ X)).symm.toHom)).comp (relayWrapIso m₁ Z m₂ X).symm.toHom

end relay

/-! ## Bystanders that hold nothing

A party with no state still has one, the unit, or an object isomorphic to it (`ctx []`); carried past a
question it changes nothing. -/

section unit

variable [Affine C] {Q : Interface C}

omit [SymmetricCategory C] in
/-- Preparing a state isomorphic to the unit and forgetting it is nothing: the unit is terminal. -/
theorem prep_unit_hom {T : C} (e : 𝟙_ C ⟶ T) (t : T ≅ 𝟙_ C) : e ≫ t.hom = 𝟙 _ := by
  rw [Affine.discard_unique (e ≫ t.hom), Affine.discard_unit]

/-- **A converter that carries a state isomorphic to the unit, attached: the resource.** -/
def carryUnitIso (T : C) (e : 𝟙_ C ⟶ T) (t : T ≅ 𝟙_ C) (R : Resource Q) :
    Resource.Iso (attach (Converter.carry Q T e) R) R where
  e := whiskerRightIso t R.State ≪≫ λ_ R.State
  init := by
    simp only [attach, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    rw [← comp_whiskerRight_assoc, prep_unit_hom e t, id_whiskerRight, Category.id_comp]
    simp
  step j := by
    have h := run_pass_hom R j t.hom
    simp only [attach, Iso.trans_hom, whiskerRightIso_hom, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [← associator_naturality_middle_assoc, reassoc_of% h]
    simp only [run_pass, Category.assoc, braiding_tensorUnit_right, braiding_inv_tensorUnit_right]
    monoidal

variable {P : Interface C}

/-- **A converter whose state is the unit, attached to `R`, as a resource on `R`'s state**: its step at
`j` runs `α`'s answer against `R`, the unit state put beside the question and taken away from the
answer. Leaves are stated with it, so that a map of states is `R`'s alone. -/
@[reducible] def attachUnit (α : Converter P Q) (t : α.State ≅ 𝟙_ C) (R : Resource P) : Resource Q where
  State := R.State
  init := R.init
  step j := (((ρ_ (Q.In j)).inv ≫ (Q.In j ◁ t.inv)) ▷ R.State) ≫ run R (α.answer j) ≫
    (((Q.Out j ◁ t.hom) ≫ (ρ_ (Q.Out j)).hom) ▷ R.State)

/-- **A converter whose state is the unit, attached**: the resource `attachUnit`. -/
def attachUnitIso (α : Converter P Q) (t : α.State ≅ 𝟙_ C) (R : Resource P) :
    Resource.Iso (attach α R) (attachUnit α t R) where
  e := whiskerRightIso t R.State ≪≫ λ_ R.State
  init := by
    simp only [attach, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    rw [← comp_whiskerRight_assoc, prep_unit_hom α.init t, id_whiskerRight, Category.id_comp]
    simp
  step j := by
    simp only [attach, attachUnit, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    have e1 : (Q.In j ◁ ((t.hom ▷ R.State) ≫ (λ_ R.State).hom)) ≫
        (((ρ_ (Q.In j)).inv ≫ (Q.In j ◁ t.inv)) ▷ R.State) = (α_ _ _ _).inv := by
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      rw [show (Q.In j ◁ (λ_ R.State).hom) ≫ ((ρ_ (Q.In j)).inv ▷ R.State) ≫
          ((Q.In j ◁ t.inv) ▷ R.State) = (α_ _ _ _).inv ≫ ((Q.In j ◁ t.inv) ▷ R.State) by monoidal,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp,
        Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id]
    rw [reassoc_of% e1]
    monoidal

end unit

end AC
