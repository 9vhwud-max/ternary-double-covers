import Ternary.FieldfareForce

/-! A unit-valued split function vanishing at stars has an omitted letter on each axis. -/
namespace Ternary.Snowcock
open Lower Chart
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p : Crane.Cuts n → Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {c : Fin n → Fin 3}
open Fieldfare
variable {q : Crane.Cuts n → Nat} {u : Cut}
def Divides (p : Crane.Cuts n → Nat) :=
  ∀ {X i}, Valid X → Free X i → Greylag.four (fun v => p ((i,v)::X))=2*p X

structure Unit (p : Crane.Cuts n → Nat) : Prop where
  root : p []=1
  perm : ∀ {X Y}, X.Perm Y → p X=p Y
  stars : ∀ {X}, Valid X → Trogon.Starred X → p X=0
  bound : ∀ {X}, Valid X → p X≤1
  split : Divides p

theorem zero (a : Divides p) (s : Valid X) (e : Free X i) (h : p X=0)
    (v : Cut) : p ((i,v)::X)=0 := by
  have t := a s e
  simp only [Greylag.four] at t
  rcases choices v with rfl|rfl|rfl|rfl <;> omega

theorem member (a : Unit p) (s : Valid X) (w : (i,u)∈X) (z : p [(i,u)]=0) :
    p X=0 := by
  have y (Y : Crane.Cuts n) (h : Valid (Y++[(i,u)])) : p (Y++[(i,u)])=0 := by
    induction Y with
    | nil => exact z
    | cons t Y ih =>
      obtain ⟨j,v⟩ := t
      obtain ⟨e,b⟩ := List.nodup_cons.mp h
      exact zero a.split b e (ih b) v
  have m := (List.perm_cons_erase w).trans
    (List.perm_append_comm (l₁:=[(i,u)]) (l₂:=X.erase (i,u)))
  rw [a.perm m]
  exact y _ ((m.map Prod.fst).nodup_iff.mp s)

theorem omitted (a : Unit p) (i : Fin n) :
    ∃ v : Fin 3, p [(i,some v)]=0 := by
  have y := a.split (X:=[]) (i:=i) (by simp [Valid]) (by simp [Free])
  rw [a.root] at y
  simp only [Greylag.four] at y
  by_cases h : p [(i,some 0)]=0
  · exact ⟨0,h⟩
  by_cases b : p [(i,some 1)]=0
  · exact ⟨1,b⟩
  exact ⟨2,by omega⟩

end Ternary.Snowcock
