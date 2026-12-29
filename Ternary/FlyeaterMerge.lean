import Ternary.MistletoebirdBound

/-! The most expensive allowed pair pays for all individual eliminating lists. -/
namespace Ternary.Flyeater
open Lower Chart
set_option maxHeartbeats 3550000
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
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
/-- R is the allowed region for numbers of extra boxes and rows.
The initial exclusions D and W are fixed before choosing columns. -/
def Ready (A D : List (Box d)) (W : List (Window d)) (R : Nat → Nat → Prop)
    (J : List (Fin d)) (i : Fin d) :=
  ∀ (Q : List (Box d)) (Y : List (Window d)), R Q.length Y.length →
    ∃ x, Pintail.NewRow A D J i x ∧ x ∉ W ∧ Active.count Q x=0 ∧ x ∉ Y

theorem fresh (a : R 0 0) (h : Ready A D W R J i) : i ∉ J := by
  obtain ⟨x,⟨p,_,b⟩,_⟩ := h [] [] a
  exact fun m => b _ m p

theorem merge (a : R 0 0) (b c : Nat) (K : List (Fin d)) (u : ∀ i∈K, ¬Ready A D W R J i) :
    ∃ (Q : List (Box d)) (Y : List (Window d)) (q w : Nat),
      R q w ∧ b*Q.length+c*Y.length ≤ K.length*(b*q+c*w) ∧
      ∀ i∈K, ∀ x, Pintail.NewRow A D J i x → x ∉ W → Active.count Q x=0 → x∈Y := by
  induction K with
  | nil => exact ⟨[],[],0,0,a,by simp,by simp⟩
  | cons i K ih =>
    have z : ∃ (B : List (Box d)) (T : List (Window d)), R B.length T.length ∧
        ∀ x, Pintail.NewRow A D J i x → x ∉ W → Active.count B x=0 → x∈T := by
      apply Classical.byContradiction
      intro l
      apply u i List.mem_cons_self
      intro B T t
      apply Classical.byContradiction
      intro f
      exact l ⟨B,T,t,fun x n m y => Classical.byContradiction (fun g => f ⟨x,n,m,y,g⟩)⟩
    obtain ⟨B,T,t,e⟩ := z
    obtain ⟨Q,Y,q,w,f,v,g⟩ := ih (fun j m => u j (List.mem_cons_of_mem _ m))
    have r : ∀ k∈i::K, ∀ x, Pintail.NewRow A D J k x → x ∉ W →
        Active.count (B++Q) x=0 → x∈T++Y := by
      intro k m x n o l
      rw [Stilts.append] at l
      rcases List.mem_cons.mp m with rfl|y
      · exact List.mem_append.mpr (.inl (e _ n o (by omega)))
      exact List.mem_append.mpr (.inr (g _ y _ n o (by omega)))
    by_cases h : b*B.length+c*T.length ≤ b*q+c*w
    · refine ⟨B++Q,T++Y,q,w,f,?_,r⟩
      simp only [List.length_append,List.length_cons,Nat.mul_add,Nat.succ_mul] at v ⊢
      omega
    have m := Nat.mul_le_mul_left K.length (Nat.le_of_not_le h)
    refine ⟨B++Q,T++Y,B.length,T.length,t,?_,r⟩
    simp only [List.length_append,List.length_cons,Nat.mul_add,Nat.succ_mul] at v m ⊢
    omega

end Ternary.Flyeater
