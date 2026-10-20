/-
# §7 Parties and local protocols

`Secure` and `Constructs` accept any converter `π : HR ⟶ HF` as the protocol, so nothing stops one
honest party from reading another's ports: a converter that wires Alice's input straight to Bob's
output "constructs" a secure channel from nothing. The composition theorems do not care, but a
security statement is only meaningful for a **local** protocol — one converter per party, the
parties side by side, communicating only through the resources.

Locality is data here, not a property checked afterwards. A **party structure** `p` is a binary tree
whose leaves are the parties; an honest interface over `p` is one interface per party, side by side;
a local protocol is one converter per party, and its converter is their tensor (`Parties.tensor`) —
a morphism of `Sys(C)^p` sent to `Sys(C)` by the tensor. Composition theorems for local protocols
are the general ones plus functoriality of the tensor:

* `seq`: two local protocols over the same parties compose party by party (`tensor_comp`);
* `par`: protocols over disjoint parties are local over the union (`tensor` of a `both` *is* `par`);
* `frame`: the untouched parties run the identity (`tensor_id`).
-/
import AC.Security

universe v u

set_option linter.unusedSectionVars false

namespace AC

open CategoryTheory MonoidalCategory

/-- A **party structure**: a binary tree whose leaves are the parties. -/
inductive Parties where
  | one : Parties
  | both (p q : Parties) : Parties

/-- The parties of a party structure. -/
def Parties.Party : Parties → Type
  | .one => Unit
  | .both p q => p.Party ⊕ q.Party

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]

/-- The honest interface of a party structure: each party's interface, side by side. -/
def Parties.iface : (p : Parties) → (p.Party → Interface C) → Interface C
  | .one, H => H ()
  | .both p q, H => p.iface (fun i => H (.inl i)) ⊕ᵢ q.iface (fun i => H (.inr i))

/-- **The converter of a local protocol**: one converter per party, side by side. -/
def Parties.tensor : (p : Parties) → {H H' : p.Party → Interface C} →
    (∀ i, Converter (H i) (H' i)) → Converter (p.iface H) (p.iface H')
  | .one, _, _, π => π ()
  | .both p q, _, _, π => (p.tensor fun i => π (.inl i)).par (q.tensor fun i => π (.inr i))

/-- Parties over disjoint structures run side by side. -/
theorem Parties.tensor_both (p q : Parties) {H H' : (Parties.both p q).Party → Interface C}
    (π : ∀ i, Converter (H i) (H' i)) :
    (Parties.both p q).tensor π =
      (p.tensor fun i => π (.inl i)).par (q.tensor fun i => π (.inr i)) := rfl

theorem Converter.Equiv.par {P Q P' Q' : Interface C} {α α' : Converter P Q}
    {β β' : Converter P' Q'} (h : α ≈ α') (h' : β ≈ β') : α.par β ≈ α'.par β' :=
  Converter.Equiv.comp (Converter.Equiv.parL h P') (Converter.Equiv.parR Q h')

/-- **The tensor preserves identities**: every party doing nothing is doing nothing. -/
theorem Parties.tensor_id : (p : Parties) → (H : p.Party → Interface C) →
    p.tensor (fun i => Converter.id (H i)) ≈ Converter.id (p.iface H)
  | .one, _ => Converter.Equiv.refl _
  | .both p q, H =>
    (Converter.Equiv.par (p.tensor_id fun i => H (.inl i)) (q.tensor_id fun i => H (.inr i))).trans
      ((parIdIso _ _).equiv.trans (parLIdIso _ _).equiv)

/-- **The tensor preserves composition**: stacking two local protocols is stacking party by
party. -/
theorem Parties.tensor_comp : (p : Parties) → {H H' H'' : p.Party → Interface C} →
    (π : ∀ i, Converter (H i) (H' i)) → (ρ : ∀ i, Converter (H' i) (H'' i)) →
    p.tensor (fun i => (π i).comp (ρ i)) ≈ (p.tensor π).comp (p.tensor ρ)
  | .one, _, _, _, _, _ => Converter.Equiv.refl _
  | .both p q, _, _, _, π, ρ =>
    (Converter.Equiv.par (p.tensor_comp (fun i => π (.inl i)) (fun i => ρ (.inl i)))
      (q.tensor_comp (fun i => π (.inr i)) (fun i => ρ (.inr i)))).trans
      (interchangeIso _ _ _ _).symm.equiv

/-! ## Constructions by local protocols -/

variable {p : Parties} {HR HT HU : p.Party → Interface C} {ER ET EU Z : Interface C}

/-- **`seq` for local protocols**: two local protocols over the same parties compose into the
local protocol that runs, at each party, the first party converter then the second. -/
theorem Constructs.seq_local {R : Converter Interface.empty (p.iface HR ⊕ᵢ ER)}
    {T : Converter Interface.empty (p.iface HT ⊕ᵢ ET)} {U : Converter Interface.empty (p.iface HU ⊕ᵢ EU)}
    {π : ∀ i, Converter (HR i) (HT i)} {ρ : ∀ i, Converter (HT i) (HU i)}
    {βR : Converter ER Z} {βT : Converter ET Z} {βU : Converter EU Z}
    {σ : Converter ET ER} {τ : Converter EU ET}
    {ε₁a : Converter (p.iface HT ⊕ᵢ Z) Interface.verdict → ℝ}
    {ε₁s : Converter (p.iface HT ⊕ᵢ ER) Interface.verdict → ℝ}
    {ε₂a : Converter (p.iface HU ⊕ᵢ Z) Interface.verdict → ℝ}
    {ε₂s : Converter (p.iface HU ⊕ᵢ ET) Interface.verdict → ℝ}
    (h₁ : Constructs R (p.tensor π) T βR βT σ ε₁a ε₁s)
    (h₂ : Constructs T (p.tensor ρ) U βT βU τ ε₂a ε₂s) :
    Constructs R (p.tensor fun i => (π i).comp (ρ i)) U βR βU (τ.comp σ)
      (fun D => ε₁a (((p.tensor ρ).parL Z).comp D) + ε₂a D)
      (fun D => ε₁s (((p.tensor ρ).parL ER).comp D) + ε₂s ((Converter.parR _ σ).comp D)) :=
  (h₁.seq h₂).of_equiv (p.tensor_comp π ρ).symm (Converter.Equiv.refl _)

/-- **`frame` for local protocols**: parties `q` that are not involved run the identity. -/
theorem Parties.tensor_frame (p q : Parties) {H H' : p.Party → Interface C}
    (π : ∀ i, Converter (H i) (H' i)) (K : q.Party → Interface C) :
    (Parties.both p q).tensor (H := Sum.elim H K) (H' := Sum.elim H' K)
      (fun | .inl i => π i | .inr j => Converter.id (K j)) ≈
      (p.tensor π).par (Converter.id (q.iface K)) :=
  Converter.Equiv.par (Converter.Equiv.refl _) (q.tensor_id K)

end AC
