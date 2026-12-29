import Ternary.CrestedhawkParity

/-! Solidity excludes any repeated tail between distinct omission classes. -/
namespace Ternary.Crestedhawk
open Lower Chart
set_option maxHeartbeats 4800000
set_option maxRecDepth 4806

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk

def Separate (A B : List (Box d)) :=
  ∀ a∈A, ∀ b∈B, ¬∀ p, hit a p=hit b p

theorem distinct_tail (z : Solid G) (a b : Box d)
    (u : (s,a)∈G) (v : (t,b)∈G) (f : s≠t) (i : port s x=true) (j : port t x=true) :
    ¬∀ p, hit a p=hit b p := by
  intro e
  have n : (⟨s,a⟩ : Box (d+1))≠⟨t,b⟩ := fun r => f (congrArg Prod.fst r)
  obtain ⟨R,w⟩ := Duskywing.front u v n
  have k : Solid (d:=d+1) [(s,a),(t,b)] :=
    Solid.prefix (d:=d+1) (A:=[(s,a),(t,b)]) (B:=R) (z.perm w)
  apply pair_forbidden k _ i j
  intro p
  change (hit a p+(hit b p+0))%2=0
  rw [e]
  omega

theorem inserted (s : Side) (t : a∈A) : (s,a)∈Nightowl.lift s A :=
  List.mem_map.mpr ⟨a,t,rfl⟩

theorem separation (z : Solid (triad A B C)) :
    Separate A B ∧ Separate A C ∧ Separate B C := by
  have i (a : Box d) (w : a∈A) : (Side.omitOne 0,a)∈triad A B C :=
    List.mem_append.mpr (.inl (inserted _ w))
  have j (b : Box d) (w : b∈B) : (Side.omitOne 1,b)∈triad A B C :=
    List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (inserted _ w))))
  have k (c : Box d) (w : c∈C) : (Side.omitOne 2,c)∈triad A B C :=
    List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (inserted _ w))))
  exact ⟨fun a u b v => distinct_tail (x:=some 2) z a b (i a u) (j b v) (by decide) rfl rfl,
    fun a u b v => distinct_tail (x:=some 1) z a b (i a u) (k b v) (by decide) rfl rfl,
    fun a u b v => distinct_tail (x:=some 0) z a b (j a u) (k b v) (by decide) rfl rfl⟩

theorem first_solid (z : Solid (triad A B C)) : Solid A :=
  Solid.strip (s:=.omitOne 0) (Solid.prefix (B:=Nightowl.lift (.omitOne 1) B ++
      Nightowl.lift (.omitOne 2) C) z)

end Ternary.Crestedhawk
