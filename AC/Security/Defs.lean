/-
# §5–7 Security: definitions

The definitions of the security layer, and nothing else; their theory is in the other files of
`AC/Security/`.

* **Resources side by side** (`pair`): honest ports with honest ports, adversarial with adversarial.
* **Security**, **availability**, **construction** (Defs 5.1–5.3), on raw converters.
* **Construction against classes of distinguishers** (§6).
* **Party structures and local protocols** (§7).
* `SysQ C`, `Sys C` up to `≈`, and resources as 1-cells of `coPara_S(SysQ C)`: the setting of the
  categorical reading of security (`AC/Security/Categorical.lean`).
-/
import AC.Sys
import AC.Quotient
import AC.CoPara.Defs

universe v u

namespace AC

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ## Resources side by side -/

section braided

variable [BraidedCategory C]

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

end braided

section closed

variable [SymmetricCategory C] [Model C]
variable {H E H' E' : Interface C}

/-- **`[X, X']`**: two resources side by side, honest ports with honest ports, adversarial ports
with adversarial ports. -/
def Converter.pair (X : Converter Interface.empty (H ⊕ᵢ E))
    (X' : Converter Interface.empty (H' ⊕ᵢ E')) :
    Converter Interface.empty ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) :=
  (((Converter.relay (Relabel.leftUnitorInv Interface.empty)).comp (X.parL Interface.empty)).comp
    (Converter.parR (H ⊕ᵢ E) X')).comp (Converter.relay (Relabel.mid H E H' E'))

/-- The right component, absorbed: a converter that runs `W'` itself beside what it is attached
to. -/
def Converter.absorbR (W' : Converter Interface.empty (H' ⊕ᵢ E')) (H E : Interface C) :
    Converter (H ⊕ᵢ E) ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) :=
  ((Converter.relay (Relabel.rightUnitorInv (H ⊕ᵢ E))).comp (Converter.parR (H ⊕ᵢ E) W')).comp
    (Converter.relay (Relabel.mid H E H' E'))

/-- The left component, absorbed. -/
def Converter.absorbL (W : Converter Interface.empty (H ⊕ᵢ E)) (H' E' : Interface C) :
    Converter (H' ⊕ᵢ E') ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) :=
  ((Converter.relay (Relabel.leftUnitorInv (H' ⊕ᵢ E'))).comp (W.parL (H' ⊕ᵢ E'))).comp
    (Converter.relay (Relabel.mid H E H' E'))

/-! ## Security, availability, constructions -/

variable {HR ER HF EF Z : Interface C}

/-- **Security** (Def 5.1): the simulator `σ` makes the ideal world `F ; (HF ◁ σ)` and the real world
`R ; (π ▷ ER)` `ε(D)`-close for every distinguisher `D`. -/
def Secure (R : Converter Interface.empty (HR ⊕ᵢ ER)) (π : Converter HR HF)
    (F : Converter Interface.empty (HF ⊕ᵢ EF)) (σ : Converter EF ER)
    (ε : Converter (HF ⊕ᵢ ER) Interface.verdict → ℝ) : Prop :=
  ∀ D, dist D (F.comp (Converter.parR HF σ)) (R.comp (π.parL ER)) ≤ ε D

/-- **Availability** (Def 5.2): with nobody attacking — the adversarial ports of both worlds blocked
into `Z` — the real and the ideal world are ε-close. -/
def Available (R : Converter Interface.empty (HR ⊕ᵢ ER)) (π : Converter HR HF)
    (F : Converter Interface.empty (HF ⊕ᵢ EF)) (βR : Converter ER Z) (βF : Converter EF Z)
    (ε : Converter (HF ⊕ᵢ Z) Interface.verdict → ℝ) : Prop :=
  ∀ D, dist D ((R.comp (π.parL ER)).comp (Converter.parR HF βR)) (F.comp (Converter.parR HF βF)) ≤ ε D

/-- **Construction** (Def 5.3): `π` constructs `F` from `R`, with simulator `σ` and blocking
converters `βR`, `βF`, within errors `εa` (availability) and `εs` (security). -/
structure Constructs (R : Converter Interface.empty (HR ⊕ᵢ ER)) (π : Converter HR HF)
    (F : Converter Interface.empty (HF ⊕ᵢ EF)) (βR : Converter ER Z) (βF : Converter EF Z)
    (σ : Converter EF ER) (εa : Converter (HF ⊕ᵢ Z) Interface.verdict → ℝ)
    (εs : Converter (HF ⊕ᵢ ER) Interface.verdict → ℝ) : Prop where
  availability : Available R π F βR βF εa
  security : Secure R π F σ εs

/-! ## Restricted distinguishers -/

section

variable {P : Interface C}

open Classical in
/-- The error `ε` on the class `𝒟`, and the trivial error `1` outside it. -/
noncomputable def restrictErr (𝒟 : Converter P Interface.verdict → Prop)
    (ε : Converter P Interface.verdict → ℝ) : Converter P Interface.verdict → ℝ :=
  fun D => if 𝒟 D then ε D else 1

end

/-- **Construction against classes of distinguishers**: availability against `𝒟a`, security
against `𝒟s`. -/
def ConstructsAgainst (𝒟a : Converter (HF ⊕ᵢ Z) Interface.verdict → Prop)
    (𝒟s : Converter (HF ⊕ᵢ ER) Interface.verdict → Prop)
    (R : Converter Interface.empty (HR ⊕ᵢ ER)) (π : Converter HR HF)
    (F : Converter Interface.empty (HF ⊕ᵢ EF)) (βR : Converter ER Z) (βF : Converter EF Z)
    (σ : Converter EF ER) (εa : Converter (HF ⊕ᵢ Z) Interface.verdict → ℝ)
    (εs : Converter (HF ⊕ᵢ ER) Interface.verdict → ℝ) : Prop :=
  Constructs R π F βR βF σ (restrictErr 𝒟a εa) (restrictErr 𝒟s εs)

end closed

/-! ## Parties and local protocols -/

/-- A **party structure**: a binary tree whose leaves are the parties. -/
inductive Parties where
  | one : Parties
  | both (p q : Parties) : Parties

/-- The parties of a party structure. -/
def Parties.Party : Parties → Type
  | .one => Unit
  | .both p q => p.Party ⊕ q.Party

section closed

variable [SymmetricCategory C] [Model C]

/-- The honest interface of a party structure: each party's interface, side by side. -/
def Parties.iface : (p : Parties) → (p.Party → Interface C) → Interface C
  | .one, H => H ()
  | .both p q, H => p.iface (fun i => H (.inl i)) ⊕ᵢ q.iface (fun i => H (.inr i))

/-- **The converter of a local protocol**: one converter per party, side by side. -/
def Parties.tensor : (p : Parties) → {H H' : p.Party → Interface C} →
    (∀ i, Converter (H i) (H' i)) → Converter (p.iface H) (p.iface H')
  | .one, _, _, π => π ()
  | .both p q, _, _, π => (p.tensor fun i => π (.inl i)).par (q.tensor fun i => π (.inr i))

end closed

/-! ## The categorical setting -/

section closed

variable [SymmetricCategory C] [Model C] {P Q : Interface C}

variable (C) in
/-- **`Sys C` up to `≈`**, as a symmetric monoidal category in Mathlib's sense. -/
abbrev SysQ := (Sys C).Q

/-- An interface as an object of `SysQ C`. -/
abbrev Interface.q (P : Interface C) : SysQ C := SetoidSMC.Q.of P

/-- A converter as a morphism of `SysQ C`. -/
abbrev Converter.q (α : Converter P Q) : P.q ⟶ Q.q := SetoidSMC.Q.hom (𝒞 := Sys C) α

/-- `SysQ C` is observational: its verdict object is `𝕍`, and `obs` descends to classes. -/
noncomputable instance : Observational (SysQ C) where
  V := (Interface.verdict (C := C)).q
  obs := Quotient.lift (fun W => obs W) (fun _ _ h => obs_congr h)

variable {S : MorphismProperty (SysQ C)} [Admissible S]

/-- The state `𝟙 = ∅` of coPara over `SysQ C`. -/
abbrev CoPara.unit : CoPara S := CoPara.of (𝟙_ (SysQ C))

/-- A resource with honest interface `H` and adversarial interface `E`, as a 1-cell `∅ ⟶ H` of
`coPara_S(SysQ C)` with coparameter `E`. -/
def Resource.bar {H E : Interface C} (R : Converter Interface.empty (H ⊕ᵢ E)) :
    (CoPara.unit : CoPara S) ⟶ CoPara.of H.q := ⟨E.q, R.q⟩

end closed

end AC
