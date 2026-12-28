import Ternary.ShoebillFloor

/-! Binary column data and exact passage to the tail. -/
namespace Ternary.Shoebill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

/-- Binary status of a pair position. Empty panels are harmless. -/
noncomputable def wide (C : List (Box d)) (i : Fin d) := 1-pin C i

theorem bounds (p : Panel A) (i : Fin d) :
    variesAt A i≤wide A i ∧ wide A i≤1 ∧ wide A i+pin A i=1 := by
  rcases p i with t|⟨v,t⟩
  · rw [wide,pin,ite_eq_left (show PairsAt A i from t),variesAt]
    split <;> omega
  have g : ¬Changes A i := by
    rintro ⟨x,m,y,n,h⟩;exact h ((t x m).trans (t y n).symm)
  rw [variesAt,ite_eq_right g,wide,pin]
  split <;> omega

theorem side_read (p : Panel A) (m : a∈A) (i : Fin d) : wide A i=isPair (axis a i) := by
  rw [wide,pin_value p m]
  cases axis a i <;> rfl

theorem tail_wide (L : List (Box (d+1))) (j : Fin d) : wide (Row L) j=wide L j.succ := by
  have r : PairsAt (Row L) j ↔ PairsAt L j.succ := by
    constructor
    · exact fun q b m => q b.2 (List.mem_map_of_mem m)
    intro q b m
    obtain ⟨c,n,rfl⟩ := List.mem_map.mp m
    exact q c n
  simp only [wide,pin,r]

theorem tail_moves (L : List (Box (d+1))) (j : Fin d) :
    variesAt (Row L) j=variesAt L j.succ := by
  have r : Changes (Row L) j ↔ Changes L j.succ := by
    constructor
    · rintro ⟨x,m,y,n,g⟩
      obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
      obtain ⟨c,l,rfl⟩ := List.mem_map.mp n
      exact ⟨b,k,c,l,g⟩
    rintro ⟨b,k,c,l,g⟩
    exact ⟨b.2,List.mem_map_of_mem k,c.2,List.mem_map_of_mem l,g⟩
  simp only [variesAt,r]

end Ternary.Shoebill
