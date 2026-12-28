import Ternary.WaxwingSlack

/-! Dyadic rows and their extremal entries. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}
variable {α : Type} {T k : Nat} {U V : List α} {r : α → α → Nat} {x y z : α}

/-- A scaled matrix of pair intersections. Occurrences are positions
in a list, not assumed to be distinct. -/
structure Frame (T : Nat) (r : α → α → Nat) (U : List α) : Prop where
  size : 0<T
  flip : ∀ a b, r a b=r b a
  unit : ∀ a∈U, ∀ b∈U, Dyadic T (r a b)
  near : ∀ a∈U, ∀ b∈U, ∀ c∈U, T≤2*r a b → r a c≤2*r b c
  row : ∀ a W, U.Perm (a::W) → total W (r a)=T

theorem permute (p : Frame T r U) (q : U.Perm V) : Frame T r V :=
  ⟨p.size,p.flip,fun _ x _ y => p.unit _ (q.mem_iff.mpr x) _ (q.mem_iff.mpr y),
    fun _ x _ y _ z => p.near _ (q.mem_iff.mpr x) _ (q.mem_iff.mpr y) _ (q.mem_iff.mpr z),
    fun a W m => p.row a W (q.trans m)⟩

theorem entry (p : Frame T r (x::y::V)) (s : V.length=k) :
    T≤2^k*r x y ∧
    (2^k*r x y=T → 0<k → ∃ a∈V, T≤2*r x a) := by
  have u (a) (m : a∈y::V) := p.unit x List.mem_cons_self a (List.mem_cons_of_mem _ m)
  have e := p.row x _ (List.Perm.refl _)
  rw [total_cons] at e
  have b := positive p.size (u _ List.mem_cons_self)
  have t := congrArg (fun j => 2^k*j) e
  rw [Nat.mul_add] at t
  obtain ⟨l,h⟩ := slack s p.size (fun a m => u a (List.mem_cons_of_mem _ m)) (by omega)
  exact ⟨by omega,fun f => h (by omega)⟩

theorem entry3 (p : Frame T r (x::y::z::V)) (s : V.length+1=k) :
    T≤2^k*r x y ∧ T≤2^k*r x z ∧ T≤2^k*r y z := by
  have a := permute p (List.Perm.cons x (List.Perm.swap z y V))
  have b := permute p ((List.Perm.swap y x (z::V)).trans
    (List.Perm.cons y (List.Perm.swap z x V)))
  exact ⟨(entry p s).1,(entry a s).1,(entry b s).1⟩

end Ternary.Waxwing
