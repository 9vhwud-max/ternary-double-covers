import Ternary.HoneysuckerMarked

/-! The same odd support branches in at least two letters for any next free coordinate. -/
namespace Ternary.Honeysucker
open Lower Chart
set_option maxHeartbeats 3120000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
open Broadbill Fernbird Songlark
open Parrotbill
variable {g : Fin n → Fin (d+1)}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper

theorem fork_at (r : Vein L V) {j : Fin (d+1)} (x : Window d) (u : Cut)
    (t : Active.count V (extendAt x j u)%2=1) :
    ∃ a b : Fin 3, a≠b ∧ Active.count V (extendAt x j (some a))%2=1 ∧
      Active.count V (extendAt x j (some b))%2=1 := by
  have h := r.clear (extendAt x j none) ⟨j,at_new _ _ _⟩
  have y := fan V j x
  apply two (h:=fun v => Active.count V (extendAt x j (some v))%2) _ (by intro v;omega)
  simp only [sum3,Greylag.four] at *
  rcases choices u with z|z|z|z <;> rw [z] at t <;> omega

theorem rotate {x : Window d} {g : Fin n → Fin (d+1)}
    (a : ∀ i k, g i=g k → i=k) (e : Free X i)
    (m : Along (relabel g X) (extendAt x (g i) u)) (v : Fin 3) :
    Along (relabel g ((i,some v)::X)) (extendAt x (g i) (some v)) := by
  intro y b
  obtain ⟨⟨k,c⟩,l,rfl⟩ := relabel_mem.mp b
  rcases List.mem_cons.mp l with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact at_new _ _ _
  have t : g k≠g i := fun q => e (List.mem_map.mpr ⟨(k,c),h,a _ _ q⟩)
  have p : axis (extendAt x (g i) u) (g k)=c := m _ (relabel_mem.mpr ⟨(k,c),h,rfl⟩)
  change axis (extendAt x (g i) (some v)) (g k)=c
  obtain ⟨z,b⟩ := old_onto (g i) (g k) t
  rw [←b,old_window] at p ⊢
  exact p

theorem fork (a : ∀ i k, f i=f k → i=k) (r : Vein A B) (m : Marked f B X)
    (e : Free X i) : ∃ u v : Fin 3, u≠v ∧ Marked f B ((i,some u)::X) ∧
        Marked f B ((i,some v)::X) := by
  cases d with
  | zero => exact Fin.elim0 (f i)
  | succ d =>
    obtain ⟨w,b,t⟩ := m
    obtain ⟨x,h⟩ := peel w (f i)
    rw [h] at b t
    obtain ⟨y,z,diff,p,q⟩ := fork_at r x _ t
    exact ⟨y,z,diff,⟨_,rotate a e b y,p⟩,⟨_,rotate a e b z,q⟩⟩

end Ternary.Honeysucker
