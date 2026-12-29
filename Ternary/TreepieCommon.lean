import Ternary.TreepieFork

/-! Two short paths with the same free coordinates have a common exterior hole. -/
namespace Ternary.Treepie
open Lower Chart
set_option maxHeartbeats 3230000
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
open Songlark
def Aligned (X Y : Path (Fin d)) := ∀ i, Free X i ↔ Free Y i

def Coincide (X : Path (Fin d)) (x y : Window d) :=
  ∀ i, Free X i → axis x i=axis y i

theorem step (a : Aligned X Y) (i : Fin d) (u v : Cut) :
    Aligned ((i,u)::X) ((i,v)::Y) := by
  intro k
  simp only [Free,List.map_cons,List.mem_cons,not_or]
  exact and_congr_right fun _ => a k

theorem cross (P Q : Fin 3 → Prop) (h : ∃ u v, u≠v ∧ P u ∧ P v)
    (w : ∃ u v, u≠v ∧ Q u ∧ Q v) : ∃ v, P v ∧ Q v := by
  obtain ⟨a,b,e,k,l⟩ := h
  obtain ⟨c,d,t,y,z⟩ := w
  have intersect : ∀ a b c d : Fin 3, a≠b → c≠d → a=c ∨ a=d ∨ b=c ∨ b=d := by decide
  rcases intersect a b c d e t with rfl|rfl|rfl|rfl
  · exact ⟨_,k,y⟩
  · exact ⟨_,k,z⟩
  · exact ⟨_,l,y⟩
  exact ⟨_,l,z⟩

theorem lift_coincide {w z : Window d} (h : Along ((i,u)::X) w)
    (t : Along ((i,u)::Y) z) (a : Coincide ((i,u)::X) w z) : Coincide X w z := by
  intro k y
  by_cases b : k=i
  · subst k;exact (h _ List.mem_cons_self).trans (t _ List.mem_cons_self).symm
  exact a k (by simpa [Free,b] using y)

theorem common {X Y : Path (Fin d)} (a : Aligned X Y)
    (h : Short M X) (t : Short N Y) :
    ∃ w z, Along X w ∧ Along Y z ∧ Coincide X w z ∧
      Active.count M w=0 ∧ Active.count N z=0 := by
  by_cases b : ∃ i, Free X i
  · obtain ⟨j,e⟩ := b
    obtain ⟨v,l,r⟩ := cross
      (fun v => Short M ((j,some v)::X))
      (fun v => Short N ((j,some v)::Y)) (fork h e) (fork t ((a j).mp e))
    obtain ⟨w,z,u,x,c,m,n⟩ := common (step a j _ _) l r
    exact ⟨w,z,fun y g => u y (List.mem_cons_of_mem _ g),
      fun y g => x y (List.mem_cons_of_mem _ g),lift_coincide u x c,m,n⟩
  obtain ⟨w,u,m⟩ := gap h
  obtain ⟨z,x,n⟩ := gap t
  exact ⟨w,z,u,x,fun i e => (b ⟨i,e⟩).elim,m,n⟩
termination_by d-X.length
decreasing_by
  have := length_le l.1
  simp only [List.length_cons] at *
  omega

end Ternary.Treepie
