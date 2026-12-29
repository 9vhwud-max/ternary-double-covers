import Ternary.TinkerbirdContrast

/-! Every parity distinction is detected on the holes of any aligned short path. -/
namespace Ternary.Tinkerbird
open Lower Chart
set_option maxHeartbeats 3240000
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
theorem new_contrast (h : Contrast A B X)
    {x : Window d} (s : Along ((i,u)::X) x) (t : bit A x≠bit B x) :
    Contrast A B ((i,u)::X) := by
  refine ⟨?_,x,s,t⟩
  rintro w y ⟨k,e,z⟩
  have a : k≠i ∧ Free X k := by simpa [Free] using e
  exact h.clear w (fun b m => y b (List.mem_cons_of_mem _ m)) ⟨k,a.2,z⟩

theorem split_contrast (h : Contrast A B X) (e : Free X i) :
    ∃ u v : Fin 3, u≠v ∧ Contrast A B ((i,some u)::X) ∧ Contrast A B ((i,some v)::X) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨w,y,t⟩ := h.used
    obtain ⟨x,a⟩ := peel w i
    rw [a] at y t
    have r := swap e y none
    have b := h.clear (extendAt x i none)
      (fun b m => r b (List.mem_cons_of_mem _ m)) ⟨i,e,at_new _ _ _⟩
    obtain ⟨u,v,diff,p,q⟩ := two A B i x _ b t
    exact ⟨u,v,diff,new_contrast h (swap e y _) p,new_contrast h (swap e y _) q⟩

theorem joint {X Y : Path (Fin d)} (a : Aligned X Y)
    (h : Short M X) (t : Contrast A B Y) :
    ∃ w z, Along X w ∧ Along Y z ∧ Coincide X w z ∧
      Active.count M w=0 ∧ bit A z≠bit B z := by
  by_cases b : ∃ i, Free X i
  · obtain ⟨j,e⟩ := b
    obtain ⟨v,l,r⟩ := Treepie.cross
      (fun v => Short M ((j,some v)::X))
      (fun v => Contrast A B ((j,some v)::Y)) (Treepie.fork h e)
        (split_contrast t ((a j).mp e))
    obtain ⟨w,z,u,x,c,m,n⟩ := joint (Treepie.step a j _ _) l r
    exact ⟨w,z,fun y g => u y (List.mem_cons_of_mem _ g),
      fun y g => x y (List.mem_cons_of_mem _ g),lift_coincide u x c,m,n⟩
  obtain ⟨w,u,m⟩ := gap h
  obtain ⟨z,x,n⟩ := t.used
  exact ⟨w,z,u,x,fun i e => (b ⟨i,e⟩).elim,m,n⟩
termination_by d-X.length
decreasing_by
  have := length_le l.1
  simp only [List.length_cons] at *
  omega

end Ternary.Tinkerbird
