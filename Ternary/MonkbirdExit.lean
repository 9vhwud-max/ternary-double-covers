import Ternary.MonkbirdTied

/-! A path of stars in any closed set leaves at least two distinct targets in that set. -/
namespace Ternary.Monkbird
open Lower Chart
set_option maxHeartbeats 3340000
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
open Crossbill
theorem exit_set {R : Fin d → Prop} (r : Bullfinch.Stress A M)
    (p : Closed A M R) (a : R i) (b : Solo A i) :
    ∃ X, Valid X ∧ Hot A M X ∧ Inside R X ∧ (i,none)∈X ∧
      ∃ j k, j≠k ∧ R j ∧ R k ∧ Reached A M X j ∧ Reached A M X k := by
  have y : Inside R [(i,none)] := by
    intro u v
    obtain rfl := List.mem_singleton.mp v
    exact ⟨a,rfl⟩
  obtain ⟨X,s,t,v,c,e⟩ := star_path r p (by simp [Valid]) (by simp) (hot_axis r b) y
  have w : (i,none)∈X := c _ List.mem_cons_self
  have z (l : Fin d) (g : Free X l) : ∃ k, k≠l ∧ R k ∧ Reached A M X k := by
    obtain ⟨x,u,h⟩ := e l g
    obtain ⟨k,f,m⟩ := u.2.1
    have j := reach u f m
    obtain ⟨i,a,b⟩ := j.2
    exact ⟨k,fun h' => h (h' ▸ m),p i (v _ a).1 _ b,j⟩
  have := room t
  obtain ⟨l,f⟩ := can_grow (X:=X) (by omega)
  obtain ⟨k,_,q,m⟩ := z l f
  obtain ⟨j,h,u,n⟩ := z k m.1
  exact ⟨X,s,t,v,w,j,k,h,u,q,n,m⟩

end Ternary.Monkbird
