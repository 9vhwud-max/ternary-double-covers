import Ternary.NightowlConstant

/-! Sides as the six edges on the four cuts. -/
namespace Ternary.Gouldian
open Lower Chart
set_option maxHeartbeats 4770000
set_option maxRecDepth 4776

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}

/-- Marking a side gives one edge on the four cuts. -/
def port (s : Side) : Option (Fin 3) → Bool
  | some i => decide (s.hit i=1)
  | none => match s with
    | .one _ => true
    | .omitOne _ => false

def val (s : Side) (x : Option (Fin 3)) := if port s x then 1 else 0


local instance cutAll (p : Option (Fin 3) → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p none ∧ ∀ i, p (some i)) (by
    constructor
    · rintro ⟨a,b⟩ (_|i)
      · exact a
      · exact b i
    exact fun h => ⟨h none,fun i => h (some i)⟩)

local instance cutSome (p : Option (Fin 3) → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  decidable_of_iff (p none ∨ ∃ i, p (some i)) (by
    constructor
    · rintro (a|⟨i,b⟩)
      · exact ⟨none,a⟩
      · exact ⟨some i,b⟩
    rintro ⟨_|i,h⟩
    · exact .inl h
    exact .inr ⟨i,h⟩)

theorem physical (s : Side) (i : Fin 3) : val s (some i)=s.hit i := by
  rcases side_bit s i with e|e <;> simp [val,port,e]

theorem four (s : Side) :
    val s none+val s (some 0)+val s (some 1)+val s (some 2)=2 := by
  cases s <;> rename_i i <;> revert i <;> decide +kernel

theorem same_port (h : port s x=true) (g : port t x=true) :
    s=t ∨ ∃ r : Side, ∀ i, (s.hit i+t.hit i)%2=r.hit i := by
  by_cases w : s=t
  · exact .inl w
  have e : ∃ j : Fin 3, (∀ i, (s.hit i+t.hit i)%2=(Side.one j).hit i) ∨
      (∀ i, (s.hit i+t.hit i)%2=(Side.omitOne j).hit i) := by
    cases s <;> cases t <;> rename_i a b <;> revert a b x <;> decide +kernel
  obtain ⟨j,r|r⟩ := e
  · exact .inr ⟨_,r⟩
  exact .inr ⟨_,r⟩

theorem through (s t u : Side) (x y : Option (Fin 3))
    (a : port s x=true) (b : port t x=true) (c : port u x=true)
    (j : s≠t) (k : s≠u) (l : t≠u) :
    port s y=true ∨ port t y=true ∨ port u y=true := by
  cases s <;> cases t <;> cases u <;> rename_i a1 b1 c1 <;>
    revert a1 b1 c1 x y <;> decide +kernel

theorem contained (s t : Side) (e : ∀ y, port t y=true → port s y=true) : t=s := by
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem spare (s : Side) : ∃ x y : Option (Fin 3), x≠y ∧ port s x=false ∧ port s y=false := by
  cases s <;> rename_i i <;> revert i <;> decide +kernel

end Ternary.Gouldian
