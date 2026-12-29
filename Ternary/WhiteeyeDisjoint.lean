import Ternary.WhiteeyeBanks

/-! Ordered pivot banks cannot overlap, even on one row. -/
namespace Ternary.Whiteeye
open Lower Chart
set_option maxHeartbeats 3570000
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
open Flyeater
variable {q₀ w₀ w s m a : Nat}
open Thrush
variable {n t : Nat}
theorem separate (h : Banks A D Q W n J Z) :
    Z.Nodup ∧ Z.length=J.length*n := by
  induction h with
  | nil => simp
  | @cons J i S T v l p b ih =>
    refine ⟨?_,by rw [List.length_append,l,ih.2,List.length_cons,Nat.succ_mul,Nat.add_comm]⟩
    apply List.nodup_append.mpr
    refine ⟨v,ih.1,?_⟩
    intro x u y a e
    subst y
    obtain ⟨k,m,g⟩ := column b a
    exact (p x u).1.2.2 _ m g

theorem simultaneous (h : Stair A D W R J) (v : ∀ w<n, R Q.length w) :
    ∃ Z : List (Window d), Banks A D Q W n J Z ∧ Z.Nodup ∧ Z.length=J.length*n := by
  induction h with
  | nil => exact ⟨[],.nil,by simp⟩
  | @cons J i u _ ih =>
    obtain ⟨S,a,b,g⟩ := bank u n v
    obtain ⟨T,t,_⟩ := ih
    have y := Banks.cons a b g t
    exact ⟨S++T,y,separate y⟩

end Ternary.Whiteeye
