import Ternary.CrossbillSplit

/-! A final hot assignment extending any chosen mixed star. -/
namespace Ternary.Crossbill
open Lower Chart
set_option maxHeartbeats 3330000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
open Cattleegret
open Crake
variable {Q : List (Box d)} {e : Nat}
open Firefinch
open Greatauk
/-- A last hot path for all possible choices of the next axis. -/
structure Crown (A M : List (Box d)) (X : Path (Fin d)) : Prop where
  valid : Valid X
  nonempty : X≠[]
  hot : Hot A M X
  last : ∀ i, Free X i → ∀ u, ¬Hot A M ((i,u)::X)

theorem find {X : Path (Fin d)} (s : Valid X) (b : X≠[]) (h : Hot A M X) :
    ∃ Y, Crown A M Y ∧ ∀ v, v∈X → v∈Y := by
  by_cases a : ∃ i, Free X i ∧ ∃ u, Hot A M ((i,u)::X)
  · obtain ⟨i,m,u,t⟩ := a
    obtain ⟨Y,k,y⟩ := find (valid_more s m u) (by simp) t
    exact ⟨Y,k,fun v e => y v (List.mem_cons_of_mem _ e)⟩
  exact ⟨X,⟨s,b,h,fun i v u w => a ⟨i,v,u,w⟩⟩,fun _ v => v⟩
termination_by d-X.length
decreasing_by
  have := length_le (valid_more s m u)
  simp only [List.length_cons] at *
  omega

theorem root (r : Bullfinch.Stress A M) (v : Solo A i) :
    ∃ X, Crown A M X ∧ (i,none)∈X := by
  obtain ⟨X,c,t⟩ := Crossbill.find (X:=[(i,none)]) (by simp [Valid]) (by simp) (hot_axis r v)
  exact ⟨X,c,t _ List.mem_cons_self⟩

theorem bound (c : Crown A M X) (f : Free X i) (u : Cut) :
    due A ((i,u)::X)≤price A M ((i,u)::X)+2 :=
  Nat.le_of_lt_succ (c.last i f u |> Nat.lt_of_not_le)

theorem sum_six (c : Crown A M X) (f : Free X i) :
    Greylag.four (fun u => price A M ((i,u)::X))+6≤
      Greylag.four (fun u => due A ((i,u)::X)) := by
  have t := due_split c.valid f A
  have m : price A M X+3≤due A X := c.hot
  rw [Crossbill.split];omega

theorem near (c : Crown A M X) (f : Free X i) (u : Cut) :
    price A M ((i,u)::X)≤due A ((i,u)::X) := by
  have a := sum_six c f
  have b := bound c f (some 0)
  have g := bound c f (some 1)
  have e := bound c f (some 2)
  have t := bound c f none
  rw [Greylag.four,Greylag.four] at a
  rcases choices u with rfl|rfl|rfl|rfl <;> omega

end Ternary.Crossbill
