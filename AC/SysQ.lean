/-
# §3 `Sys C` up to `≈`: where equations between systems are proved

`SysQ C` is the quotient of `Sys C` (`AC/Quotient.lean`): a symmetric monoidal category in Mathlib's
sense, in which every law of `Sys C` holds on the nose. Every equation between systems in the rest of
the core is proved here, by sending both sides to `SysQ C` (`Converter.q`) and normalising with
Mathlib's monoidal lemmas (the `sysq` tactic); distances only see classes (`dist_q`).

* Stacking is composition, `▷` and `◁` are `parL` and `parR`, and the structural isomorphisms are the
  relays of the structural relabellings. Relays compose as relabellings do, so a relay is determined by
  where it sends ports (`q_relay_congr`); in particular the middle-four interchange of `⊕` is Mathlib's
  `tensorμ` (`q_relay_mid`).
* **For resources, contextual equivalence is indistinguishability** (`resource_equiv_iff`).
-/
import AC.Sys
import AC.Quotient
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe v u

namespace AC

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The middle-four interchange of `⊕`. -/
@[reducible] def Relabel.mid (H E H' E' : Interface C) :
    Relabel ((H ⊕ᵢ E) ⊕ᵢ (H' ⊕ᵢ E')) ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) where
  f
    | .inl (.inl h) => .inl (.inl h)
    | .inl (.inr h') => .inr (.inl h')
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr e') => .inr (.inr e')
  hIn
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  hOut
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

section ports

variable (H E H' E' : Interface C)

omit [Category.{v} C] [MonoidalCategory C]

theorem Relabel.mid_f_ll (h : H.Port) : (Relabel.mid H E H' E').f (.inl (.inl h)) = .inl (.inl h) :=
  rfl
theorem Relabel.mid_f_lr (h : H'.Port) : (Relabel.mid H E H' E').f (.inl (.inr h)) = .inr (.inl h) :=
  rfl
theorem Relabel.mid_f_rl (e : E.Port) : (Relabel.mid H E H' E').f (.inr (.inl e)) = .inl (.inr e) :=
  rfl
theorem Relabel.mid_f_rr (e : E'.Port) : (Relabel.mid H E H' E').f (.inr (.inr e)) = .inr (.inr e) :=
  rfl

end ports

variable [SymmetricCategory C] [Model C] {P Q S : Interface C}

variable (C) in
/-- **`Sys C` up to `≈`**, as a symmetric monoidal category in Mathlib's sense. -/
abbrev SysQ := (Sys C).Q

/-- An interface as an object of `SysQ C`. -/
abbrev Interface.q (P : Interface C) : SysQ C := SetoidSMC.Q.of P

/-- A converter as a morphism of `SysQ C`. -/
abbrev Converter.q (α : Converter P Q) : P.q ⟶ Q.q := SetoidSMC.Q.hom (𝒞 := Sys C) α

theorem Converter.q_eq_q {α β : Converter P Q} : α.q = β.q ↔ α ≈ β := SetoidSMC.Q.hom_eq_hom

theorem Converter.q_surjective (f : P.q ⟶ Q.q) : ∃ α : Converter P Q, α.q = f :=
  SetoidSMC.Q.hom_surjective f

/-! ## The operations, in `SysQ C` -/

@[simp] theorem Converter.q_id : (Converter.id P).q = 𝟙 P.q := rfl

@[simp] theorem Converter.q_comp (α : Converter P Q) (β : Converter Q S) :
    (α.comp β).q = α.q ≫ β.q := rfl

/-- Identities stay at sums: `𝟙 ((P ⊕ S).q)`, not `𝟙 (P.q ⊗ S.q)`, which `simp` cannot match. -/
@[simp high] theorem Converter.q_id_parL : ((Converter.id P).parL S).q = 𝟙 (P ⊕ᵢ S).q :=
  SetoidSMC.Q.sound (parLIdHom P S).equiv

@[simp high] theorem Converter.q_parR_id : (Converter.parR P (Converter.id S)).q = 𝟙 (P ⊕ᵢ S).q :=
  SetoidSMC.Q.sound (parRIdHom P S).equiv

@[simp] theorem q_id_whiskerRight : 𝟙 P.q ▷ S.q = 𝟙 (P ⊕ᵢ S).q := id_whiskerRight _ _

@[simp] theorem q_whiskerLeft_id : P.q ◁ 𝟙 S.q = 𝟙 (P ⊕ᵢ S).q := MonoidalCategory.whiskerLeft_id _ _

@[simp] theorem Converter.q_parL (α : Converter P Q) : (α.parL S).q = α.q ▷ S.q := rfl

@[simp] theorem Converter.q_parR (β : Converter Q S) : (Converter.parR P β).q = P.q ◁ β.q := rfl

@[simp high] theorem Converter.q_par {P' Q' : Interface C} (α : Converter P Q) (β : Converter P' Q') :
    (α.par β).q = α.q ⊗ₘ β.q := by rw [tensorHom_def]; rfl

theorem Converter.Equiv.par {P' Q' : Interface C} {α α' : Converter P Q} {β β' : Converter P' Q'}
    (h : α ≈ α') (h' : β ≈ β') : α.par β ≈ α'.par β' :=
  Converter.q_eq_q.1 (by rw [Converter.q_par, Converter.q_par, Converter.q_eq_q.2 h, Converter.q_eq_q.2 h'])

theorem Converter.id_par_id : (Converter.id P).par (Converter.id S) ≈ Converter.id (P ⊕ᵢ S) :=
  Converter.q_eq_q.1 (by rw [Converter.q_par, Converter.q_id, Converter.q_id, id_tensorHom_id]; rfl)

/-- **Interchange**: pairing two stacks is stacking the two pairs. -/
theorem Converter.interchange {P' Q' S' : Interface C} (α : Converter P Q) (α' : Converter Q S)
    (β : Converter P' Q') (β' : Converter Q' S') :
    (α.comp α').par (β.comp β') ≈ (α.par β).comp (α'.par β') :=
  Converter.q_eq_q.1 (by
    rw [Converter.q_par, Converter.q_comp, Converter.q_comp, Converter.q_comp, Converter.q_par,
      Converter.q_par, tensorHom_comp_tensorHom])

theorem q_assoc_hom (P Q S : Interface C) :
    (α_ P.q Q.q S.q).hom = (Converter.relay (Relabel.assoc P Q S)).q := rfl

theorem q_assoc_inv (P Q S : Interface C) :
    (α_ P.q Q.q S.q).inv = (Converter.relay (Relabel.assocInv P Q S)).q := rfl

theorem q_braid (P Q : Interface C) : (β_ P.q Q.q).hom = (Converter.relay (Relabel.braid P Q)).q := rfl

@[simp] theorem q_leftUnitorInv (P : Interface C) :
    (Converter.relay (Relabel.leftUnitorInv P)).q = (λ_ P.q).inv := rfl

@[simp] theorem q_rightUnitorInv (P : Interface C) :
    (Converter.relay (Relabel.rightUnitorInv P)).q = (ρ_ P.q).inv := rfl

@[reassoc] theorem q_relay_comp (m : Relabel P Q) (m' : Relabel Q S) :
    (Converter.relay m).q ≫ (Converter.relay m').q = (Converter.relay (m.comp m')).q :=
  SetoidSMC.Q.sound (relay_comp_equiv m m')

/-- A relay is determined by where it sends ports. -/
theorem q_relay_congr {m m' : Relabel P Q} (h : ∀ j, m.f j = m'.f j) :
    (Converter.relay m).q = (Converter.relay m').q :=
  SetoidSMC.Q.sound (relay_congr h)

theorem q_parR_relay (X : Interface C) (m : Relabel P Q) :
    X.q ◁ (Converter.relay m).q = (Converter.relay ((Relabel.id X).sum m)).q :=
  SetoidSMC.Q.sound (relayParRHom X m).equiv

theorem q_parL_relay (m : Relabel P Q) (X : Interface C) :
    (Converter.relay m).q ▷ X.q = (Converter.relay (m.sum (Relabel.id X))).q :=
  SetoidSMC.Q.sound (relayParLHom m X).equiv

/-- **The middle-four interchange of `⊕` is `tensorμ`.** -/
@[simp] theorem q_relay_mid (H E H' E' : Interface C) :
    (Converter.relay (Relabel.mid H E H' E')).q = tensorμ H.q E.q H'.q E'.q := by
  simp only [tensorμ, q_assoc_hom, q_assoc_inv, q_braid, q_parL_relay, q_parR_relay, q_relay_comp_assoc]
  erw [q_assoc_hom H E (H' ⊕ᵢ E'), q_assoc_inv H H' (E ⊕ᵢ E'), q_relay_comp_assoc, q_relay_comp]
  exact q_relay_congr (by rintro ((h | h') | (e | e')) <;> rfl)

/-- Normalise an equation of `SysQ C`: converters to morphisms, then Mathlib's monoidal lemmas. -/
macro "sysq" : tactic => `(tactic| simp only [Converter.q_id, Converter.q_comp, Converter.q_parL,
  Converter.q_parR, Converter.q_par, q_id_whiskerRight, q_whiskerLeft_id, q_leftUnitorInv,
  q_rightUnitorInv, q_relay_mid, Category.assoc, Category.id_comp, Category.comp_id, comp_whiskerRight,
  MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc, whisker_exchange])

/-! ## Distances see classes -/

theorem dist_q {D : Converter P Interface.verdict} {W₁ W₂ V₁ V₂ : Converter Interface.empty P}
    (h₁ : W₁.q = V₁.q) (h₂ : W₂.q = V₂.q) : dist D W₁ W₂ = dist D V₁ V₂ :=
  dist_congr (Converter.q_eq_q.1 h₁) (Converter.q_eq_q.1 h₂)

/-- Bound a distance by one between equal systems. -/
theorem dist_le_of_q {D : Converter P Interface.verdict} {W₁ W₂ V₁ V₂ : Converter Interface.empty P}
    {e : ℝ} (h : dist D V₁ V₂ ≤ e) (h₁ : W₁.q = V₁.q) (h₂ : W₂.q = V₂.q) : dist D W₁ W₂ ≤ e :=
  (dist_q h₁ h₂).trans_le h

/-- Bound a distance by one with a converter `α` absorbed into the distinguisher. -/
theorem dist_le_of_reindex {D : Converter Q Interface.verdict} {α : Converter P Q}
    {W₁ W₂ : Converter Interface.empty Q} {V₁ V₂ : Converter Interface.empty P} {e : ℝ}
    (h : dist (α.comp D) V₁ V₂ ≤ e) (h₁ : W₁.q = V₁.q ≫ α.q) (h₂ : W₂.q = V₂.q ≫ α.q) :
    dist D W₁ W₂ ≤ e := by
  rw [dist_q (V₁ := V₁.comp α) (V₂ := V₂.comp α) h₁ h₂, dist_reindex]; exact h

/-! ## For resources, contextual equivalence is indistinguishability -/

/-- A context's resource, moved past a resource `W`. -/
theorem ctx_absorb (W : Converter Interface.empty Q) {X : Interface C}
    (W₀ : Converter Interface.empty (Interface.empty ⊕ᵢ X)) :
    (W₀.comp (W.parL X)).q = (W.comp ((Converter.relay (Relabel.rightUnitorInv Q)).comp
      (Converter.parR Q (W₀.comp (Converter.relay (Relabel.leftUnitor X)))))).q := by
  have h₀ : W₀.q = (λ_ (𝟙_ (SysQ C))).inv ≫ _ ◁ (W₀.q ≫ (λ_ X.q).hom) := by
    simp only [id_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Converter.q_comp, Converter.q_parL, Converter.q_parR, q_rightUnitorInv]
  conv_lhs => rw [h₀]
  rw [Category.assoc, whisker_exchange, unitors_inv_equal, rightUnitor_inv_naturality_assoc]
  rfl

/-- **For resources, contextual equivalence is indistinguishability**: two resources are equal in
`Sys C` exactly when every distinguisher sees them alike. -/
theorem resource_equiv_iff {W W' : Converter Interface.empty Q} :
    W ≈ W' ↔ ∀ D : Converter Q Interface.verdict, obs (W.comp D) = obs (W'.comp D) := by
  refine ⟨fun h D => obs_congr (h.comp_left D), fun h X W₀ D => ?_⟩
  rw [obs_congr ((Converter.q_eq_q.1 (ctx_absorb W W₀)).comp_left D),
    obs_congr ((Converter.q_eq_q.1 (ctx_absorb W' W₀)).comp_left D),
    obs_congr (Converter.assocHom _ _ _).equiv, obs_congr (Converter.assocHom _ _ _).equiv]
  exact h _

end AC
