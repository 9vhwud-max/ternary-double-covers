import Ternary.RingEnd

namespace Ternary.Span
open Chart Lower
variable {α : Type} {D : List α} {p : α → Fin 5 → Fin 3}

/-- Zero encodes a free binary coordinate. A box with a missing
outer restriction is not counted. A full free triangle has already
been paid as a panel and is therefore omitted. -/
def ok (a : Fin 5 → Bool) (r : Fin 5) : Bool :=
  !(a (r+2) || a (r+4) || (a r && a (r+1) && a (r+3)))

def cap (a : Fin 5 → Bool) (r : Fin 5) :=
  if ok a r then (1+(a r).toNat) * (1+(a (r+1)).toNat) * (1+(a (r+3)).toNat) else 0

def core (a : Fin 5 → Bool) (r : Fin 5) : Bool := a r && a (r+3)

/-- At maximum capacity only the two shared pairs in any active
triangle are possible. An occurrence can use only one shared pair. -/
def Valid (a : Fin 5 → Bool) :=
  sumI (cap a) ≤ 8 ∧ (sumI (cap a) = 8 →
    sumI (fun r => (core a r).toNat) = 1 ∧
    ∀ r, ok a r = true →
      (core a r = true ∧ a (r+1) = false) ∨ (core a (r+3) = true ∧ a r = false))

def vec (a b c d e : Bool) (i : Fin 5) :=
  match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem table (a : Fin 5 → Bool) : Valid a := by
  have t : ∀ a b c d e, Valid (vec a b c d e) := by
    unfold Valid;decide +kernel
  have eq : a = vec (a 0) (a 1) (a 2) (a 3) (a 4) := by
    funext i; rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq];exact t _ _ _ _ _

def mask (p : α → Fin 5 → Fin 3) (t : α) (r : Fin 5) : Bool := decide (p t r = 0)

def match1 (i j : Fin 3) : Nat := if i=0 ∨ i=j then 1 else 0

def hit (p : α → Fin 5 → Fin 3) (r : Fin 5) (i j k : Fin 3) (t : α) :=
  if ok (mask p t) r then
    match1 (p t r) i * match1 (p t (r+1)) j * match1 (p t (r+3)) k else 0

def Complete (D : List α) (p : α → Fin 5 → Fin 3) :=
  ∀ r i j k, (i=1 ∨ i=2) → (j=1 ∨ j=2) → (k=1 ∨ k=2) →
    ∃ t ∈ D, hit p r i j k t = 1

def all8 (g : Fin 3 → Fin 3 → Fin 3 → Nat) :=
  g 1 1 1 + g 1 1 2 + g 1 2 1 + g 1 2 2 + g 2 1 1 + g 2 1 2 + g 2 2 1 + g 2 2 2

private theorem prod3 : ∀ i j k : Fin 3,
    all8 (fun a b c => match1 i a * match1 j b * match1 k c) =
      (1+(decide (i=0)).toNat) * (1+(decide (j=0)).toNat) * (1+(decide (k=0)).toNat) :=
  by decide +kernel

theorem hits8 (p : α → Fin 5 → Fin 3) (r : Fin 5) (t : α) :
    all8 (fun i j k => hit p r i j k t) = cap (mask p t) r := by
  by_cases h : ok (mask p t) r = true
  · simp only [cap,hit,h,ite_true];exact prod3 _ _ _
  simp [cap,all8,hit,h]

theorem below {f : α → Nat} {t : α} (m : t ∈ D) : f t ≤ total D f := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem m
  simp [total];omega

theorem row (h : Complete D p) (r : Fin 5) : 8 ≤ total D (fun t => cap (mask p t) r) := by
  have one (i j k) (a : i=1 ∨ i=2) (b : j=1 ∨ j=2) (c : k=1 ∨ k=2) :
      1 ≤ total D (hit p r i j k) := by
    obtain ⟨t,m,e⟩ := h r i j k a b c
    exact Nat.le_trans (Nat.le_of_eq e.symm) (below m)
  have v : 8 ≤ all8 (fun i j k => total D (hit p r i j k)) := by
    simp only [all8]
    have a : (1:Fin 3)=1 ∨ (1:Fin 3)=2 := .inl rfl
    have b : (2:Fin 3)=1 ∨ (2:Fin 3)=2 := .inr rfl
    have := one _ _ _ a a a; have := one _ _ _ a a b
    have := one _ _ _ a b a; have := one _ _ _ a b b
    have := one _ _ _ b a a; have := one _ _ _ b a b
    have := one _ _ _ b b a; have := one _ _ _ b b b
    omega
  simp only [←hits8,all8,total_plus] at v ⊢
  exact v

theorem lower (h : Complete D p) :
    40 ≤ total D (fun t => sumI (cap (mask p t))) := by
  have m := sumI_mono (f:=fun _ => 8) (row h)
  rw [sumI_swap] at m
  exact m

end Ternary.Span
