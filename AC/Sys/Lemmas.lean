/-
# §3 `Sys C`: the lemmas behind the theorem

Everything `AC/Sys.lean` needs to prove that `Sys C` is a setoid-enriched symmetric monoidal
category:

* **Conjugation** (`equiv_of_conj`): whiskered `f`, attached to a resource, is `f` whiskered by a
  different interface, attached to a relabelled resource and relabelled back. This gives congruence of
  whiskering and every naturality square.
* **Relays** compose as their relabellings do, so the laws between structural maps only (pentagon,
  hexagons, …) are laws between port maps.
-/
import AC.System.Equiv
import AC.SetoidSMC

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {P P' Q Q' S X Y : Interface C}

/-! ## Restricted resources: a normal form -/

/-- The left injection of a sum, as a relabelling. -/
@[reducible] def Relabel.inl (P P' : Interface C) : Relabel (P ⊕ᵢ P') P :=
  ⟨Sum.inl, fun _ => rfl, fun _ => rfl⟩

/-- The right injection of a sum, as a relabelling. -/
@[reducible] def Relabel.inr (P P' : Interface C) : Relabel (P ⊕ᵢ P') P' :=
  ⟨Sum.inr, fun _ => rfl, fun _ => rfl⟩

theorem run_restrict_restrict (m : Relabel P Q) (m' : Relabel Q S) (R : Resource P) {A B : C}
    (p : Prog S A B) : run ((R.restrict m).restrict m') p = run (R.restrict (m.comp m')) p := by
  have h := run_iso' (⟨_root_.CategoryTheory.Iso.refl _, by simp, fun k => by simp⟩ :
    Resource.Iso ((R.restrict m).restrict m') (R.restrict (m.comp m'))) p
  simp at h
  exact h.trans (Category.comp_id _)

theorem run_embedL' (R : Resource (P ⊕ᵢ P')) {A B : C} (p : Prog P A B) :
    run R p.embedL = run (R.restrict (Relabel.inl P P')) p := by
  have h := run_iso' (⟨_root_.CategoryTheory.Iso.refl _, by simp, fun k => by simp⟩ :
    Resource.Iso R.restrictL (R.restrict (Relabel.inl P P'))) p
  simp at h
  rw [run_embedL]
  exact h.trans (Category.comp_id _)

theorem run_embedR' (R : Resource (P ⊕ᵢ P')) {A B : C} (p : Prog P' A B) :
    run R p.embedR = run (R.restrict (Relabel.inr P P')) p := by
  have h := run_iso' (⟨_root_.CategoryTheory.Iso.refl _, by simp, fun k => by simp⟩ :
    Resource.Iso R.restrictR (R.restrict (Relabel.inr P P'))) p
  simp at h
  rw [run_embedR]
  exact h.trans (Category.comp_id _)

/-! ## Conjugation -/

section closed

variable [SymmetricCategory C] [Model C]

/-- **Conjugation.** If `γ`, whiskered by any `Y` and attached to any resource, is `α` whiskered by
`Z Y`, attached to the relabelled resource and relabelled back — and likewise `γ'` and `α'` — then
`α ≈ α'` gives `γ ≈ γ'`. -/
theorem equiv_of_conj {A B : Interface C} {γ γ' : Converter A B} {α α' : Converter P Q}
    (h : α ≈ α') (Z : Interface C → Interface C) (mi : ∀ Y, Relabel (A ⊕ᵢ Y) (P ⊕ᵢ Z Y))
    (mo : ∀ Y, Relabel (Q ⊕ᵢ Z Y) (B ⊕ᵢ Y))
    (hγ : ∀ Y R, Resource.Iso (attach (γ.parL Y) R)
      ((attach (α.parL (Z Y)) (R.restrict (mi Y))).restrict (mo Y)))
    (hγ' : ∀ Y R, Resource.Iso (attach (γ'.parL Y) R)
      ((attach (α'.parL (Z Y)) (R.restrict (mi Y))).restrict (mo Y))) : γ ≈ γ' := by
  rw [equiv_iff] at h ⊢
  intro Y R D
  have key : ∀ (δ : Converter A B) (β : Converter P Q),
      Resource.Iso (attach (δ.parL Y) R)
        ((attach (β.parL (Z Y)) (R.restrict (mi Y))).restrict (mo Y)) →
      (attach D (attach (δ.parL Y) R)).obs =
        (attach ((Converter.relay (mo Y)).comp D) (attach (β.parL (Z Y)) (R.restrict (mi Y)))).obs :=
    fun δ β hδ =>
      ((hδ.trans (attachRelayIso _ _).symm).under D |>.trans (attachCompIso _ _ _).symm).obs_eq
  rw [key γ α (hγ Y R), key γ' α' (hγ' Y R)]
  exact h (Z Y) _ _

/-! ## Congruence of whiskering -/

/-- `f ▷ X`, whiskered by `Y`, is `f ▷ (X ⊕ Y)` conjugated by the associator. -/
def whiskerRightConj (f : Converter P Q) (X Y : Interface C) (R : Resource ((P ⊕ᵢ X) ⊕ᵢ Y)) :
    Resource.Iso (attach ((f.parL X).parL Y) R)
      ((attach (f.parL (X ⊕ᵢ Y)) (R.restrict (Relabel.assoc P X Y))).restrict
        (Relabel.assocInv Q X Y)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  step := by
    rintro ((q | x) | y)
    · simp [attach, -run_embedL, run_embedL', run_restrict_restrict]
    · simp [attach, run_pass]
    · simp [attach, run_pass]


/-- **`‖` respects `≈` on the left.** -/
theorem Converter.Equiv.parL {f f' : Converter P Q} (h : f ≈ f') (X : Interface C) :
    f.parL X ≈ f'.parL X :=
  equiv_of_conj h (fun Y => X ⊕ᵢ Y) (fun Y => Relabel.assoc P X Y) (fun Y => Relabel.assocInv Q X Y)
    (whiskerRightConj f X) (whiskerRightConj f' X)

/-- Moving a left neighbour into the side interface. -/
@[reducible] def Relabel.shiftIn (X P Y : Interface C) : Relabel ((X ⊕ᵢ P) ⊕ᵢ Y) (P ⊕ᵢ (X ⊕ᵢ Y)) where
  f
    | .inl p => .inl (.inr p)
    | .inr (.inl x) => .inl (.inl x)
    | .inr (.inr y) => .inr y
  hIn
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  hOut
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

/-- Moving the side interface's first part back to the left. -/
@[reducible] def Relabel.shiftOut (Q X Y : Interface C) : Relabel (Q ⊕ᵢ (X ⊕ᵢ Y)) ((X ⊕ᵢ Q) ⊕ᵢ Y) where
  f
    | .inl (.inl x) => .inr (.inl x)
    | .inl (.inr q) => .inl q
    | .inr y => .inr (.inr y)
  hIn
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  hOut
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl

/-- `X ◁ g`, whiskered by `Y`, is `g ▷ (X ⊕ Y)` conjugated by moving `X` across. -/
def whiskerLeftConj (X : Interface C) (g : Converter P Q) (Y : Interface C)
    (R : Resource ((X ⊕ᵢ P) ⊕ᵢ Y)) :
    Resource.Iso (attach ((Converter.parR X g).parL Y) R)
      ((attach (g.parL (X ⊕ᵢ Y)) (R.restrict (Relabel.shiftIn X P Y))).restrict
        (Relabel.shiftOut Q X Y)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  step := by
    rintro ((x | q) | y)
    · simp [attach, -run_embedL, run_embedL', run_pass]
    · simp [attach, -run_embedL, -run_embedR, run_embedL', run_embedR', run_restrict_restrict]
    · simp [attach, run_pass]

/-- **`‖` respects `≈` on the right.** -/
theorem Converter.Equiv.parR (X : Interface C) {g g' : Converter P Q} (h : g ≈ g') :
    Converter.parR X g ≈ Converter.parR X g' :=
  equiv_of_conj h (fun Y => X ⊕ᵢ Y) (fun Y => Relabel.shiftIn X P Y) (fun Y => Relabel.shiftOut Q X Y)
    (whiskerLeftConj X g) (whiskerLeftConj X g')

end closed

/-! ## Relays compose as relabellings do -/

section braided

variable [BraidedCategory C]

omit [BraidedCategory C] in
theorem run_relabelIn (m : Relabel P Q) (δ : Converter Q S) (R : Resource P) (k : S.Port) :
    run R ((δ.relabelIn m).answer k) = run (R.restrict m) (δ.answer k) := run_rename _ _ _

/-- The relay of the identity relabelling is the identity converter. -/
def relayIdHom (P : Interface C) :
    Converter.Hom (Converter.relay (Relabel.id P)) (Converter.id P) where
  h := 𝟙 _
  init := by simp
  answer R k := by simp [run]

/-- A relay beside `X` is the relay of the relabelling beside the identity on `X`. -/
def relayParLHom (m : Relabel P Q) (X : Interface C) :
    Converter.Hom ((Converter.relay m).parL X) (Converter.relay (m.sum (Relabel.id X))) where
  h := 𝟙 _
  init := by simp
  answer R k := by
    rcases k with q | x
    · simp only [Converter.relay, Converter.parL, run_embedL, run,
        MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
      monoidal
    · simp [run_pass, run, braiding_tensorUnit_right, braiding_inv_tensorUnit_right]

/-- `X` beside a relay is the relay of the identity on `X` beside the relabelling. -/
def relayParRHom (X : Interface C) (m : Relabel P Q) :
    Converter.Hom (Converter.parR X (Converter.relay m)) (Converter.relay ((Relabel.id X).sum m)) where
  h := 𝟙 _
  init := by simp
  answer R k := by
    rcases k with x | q
    · simp [run_pass, run, braiding_tensorUnit_right, braiding_inv_tensorUnit_right]
    · simp only [Converter.relay, Converter.parR, run_embedR, run,
        MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
      monoidal

/-! ### The naturality squares, as correspondences between renamings -/

/-- Compare two renamings of a whiskered converter, port by port. -/
macro (name := natTac) "nat_tac" : tactic => `(tactic| (simp [run_comp, run_precomp, run_relabelIn, -run_embedL, -run_embedR,
  run_embedL', run_embedR', run_restrict_restrict, run_pass]))

/-- Naturality of the associator in its first component. -/
def natAssocLeft {X X' : Interface C} (f : Converter X X') (Y Z : Interface C) :
    Converter.Hom (((f.parL Y).parL Z).relabelOut (Relabel.assoc X' Y Z))
      ((f.parL (Y ⊕ᵢ Z)).relabelIn (Relabel.assoc X Y Z)) where
  h := 𝟙 _
  init := by simp
  answer R k := by
    rcases k with x | (y | z) <;> nat_tac

/-- Naturality of the associator in its middle component. -/
def natAssocMiddle (X : Interface C) {Y Y' : Interface C} (f : Converter Y Y') (Z : Interface C) :
    Converter.Hom (((Converter.parR X f).parL Z).relabelOut (Relabel.assoc X Y' Z))
      ((Converter.parR X (f.parL Z)).relabelIn (Relabel.assoc X Y Z)) where
  h := 𝟙 _
  init := by simp
  answer R k := by
    rcases k with x | (y | z) <;> nat_tac

/-- Naturality of the associator in its last component. -/
def natAssocRight (X Y : Interface C) {Z Z' : Interface C} (f : Converter Z Z') :
    Converter.Hom ((Converter.parR (X ⊕ᵢ Y) f).relabelOut (Relabel.assoc X Y Z'))
      ((Converter.parR X (Converter.parR Y f)).relabelIn (Relabel.assoc X Y Z)) where
  h := 𝟙 _
  init := by simp
  answer R k := by
    rcases k with x | (y | z) <;> nat_tac

/-- Naturality of the left unitor. -/
def natLeftUnitor {X Y : Interface C} (f : Converter X Y) :
    Converter.Hom ((Converter.parR Interface.empty f).relabelOut (Relabel.leftUnitor Y))
      (f.relabelIn (Relabel.leftUnitor X)) where
  h := 𝟙 _
  init := by simp
  answer R k := by nat_tac

/-- Naturality of the right unitor. -/
def natRightUnitor {X Y : Interface C} (f : Converter X Y) :
    Converter.Hom ((f.parL Interface.empty).relabelOut (Relabel.rightUnitor Y))
      (f.relabelIn (Relabel.rightUnitor X)) where
  h := 𝟙 _
  init := by simp
  answer R k := by nat_tac

/-- Naturality of the braiding in its first component. -/
def natBraidLeft {X X' : Interface C} (f : Converter X X') (Y : Interface C) :
    Converter.Hom ((f.parL Y).relabelOut (Relabel.braid X' Y))
      ((Converter.parR Y f).relabelIn (Relabel.braid X Y)) where
  h := 𝟙 _
  init := by simp
  answer R k := by
    rcases k with y | x <;> nat_tac

/-- Naturality of the braiding in its second component. -/
def natBraidRight (X : Interface C) {Y Y' : Interface C} (f : Converter Y Y') :
    Converter.Hom ((Converter.parR X f).relabelOut (Relabel.braid X Y'))
      ((f.parL X).relabelIn (Relabel.braid X Y)) where
  h := 𝟙 _
  init := by simp
  answer R k := by
    rcases k with y | x <;> nat_tac

end braided

section closed

variable [SymmetricCategory C] [Model C]

theorem relay_congr {m m' : Relabel P Q} (h : ∀ j, m.f j = m'.f j) :
    Converter.relay m ≈ Converter.relay m' := by
  obtain rfl : m = m' := Relabel.ext (funext h)
  exact Converter.Equiv.refl _

theorem relay_comp_equiv (m : Relabel P Q) (m' : Relabel Q S) :
    (Converter.relay m).comp (Converter.relay m') ≈ Converter.relay (m.comp m') :=
  (relayCompHom m (Converter.relay m')).equiv.trans <| Converter.Hom.equiv
    { h := 𝟙 _
      init := by simp
      answer := fun R k => by
        simp only [Converter.relabelIn, Converter.relay, run_rename, run, Resource.restrict_step,
          Resource.restrict_State, Relabel.comp,
          MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
        rw [← eqToHom_trans (m'.hIn k) (m.hIn (m'.f k)),
          ← eqToHom_trans (m.hOut (m'.f k)).symm (m'.hOut k).symm]
        monoidal }

/-- Two relabellings that undo each other give inverse relays. -/
theorem relay_inverse {m : Relabel P Q} {m' : Relabel Q P} (h : ∀ j, m.f (m'.f j) = j) :
    (Converter.relay m).comp (Converter.relay m') ≈ Converter.id P :=
  (relay_comp_equiv m m').trans ((relay_congr h).trans (relayIdHom P).equiv)

/-! ## Naturality -/

/-- To prove a naturality square, compare the two renamings of the converter. -/
theorem natural_of {γ : Converter P Q} {δ : Converter P' S} {m : Relabel Q S} {m' : Relabel P P'}
    (h : Converter.Hom (γ.relabelOut m) (δ.relabelIn m')) :
    γ.comp (Converter.relay m) ≈ (Converter.relay m').comp δ :=
  (compRelayHom γ m).equiv.trans (h.equiv.trans (relayCompHom m' δ).equiv.symm)

/-! ## Laws between structural maps -/

theorem relay_comp3 {T : Interface C} (m₁ : Relabel P Q) (m₂ : Relabel Q S) (m₃ : Relabel S T) :
    (Converter.relay m₁).comp ((Converter.relay m₂).comp (Converter.relay m₃)) ≈
      Converter.relay (m₁.comp (m₂.comp m₃)) :=
  (Converter.Equiv.comp_right _ (relay_comp_equiv m₂ m₃)).trans (relay_comp_equiv _ _)

end closed

end AC
