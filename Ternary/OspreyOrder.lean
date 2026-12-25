import Ternary.OspreyTwelve

/-! Only the order 7,8,12 can fit a budget of one on a matched direction. -/
namespace Ternary.Osprey
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

open Dipper
open Wagtail hiding packet

def rankAt (A : List (Box 6)) (i : Fin 6) (v : Z) (m : Nat) :=
  C (restrictList A i v) m

structure Ends (A : List (Box 6)) (i : Fin 6) (u v w : Z) : Prop where
  vu : v≠u
  wu : w≠u
  vw : v≠w
  pin : rankAt A i u 1=5
  left : rankAt A i v 1=3
  right : rankAt A i w 1=3
  seven : rankAt A i u 2=7
  eight : rankAt A i v 2=8
  twelve : rankAt A i w 2=12
  clear : gap (restrictList A i w)=0

theorem force_order (H : Arms A s r o) (D : Layout A i j k l r s) (x : Xij A i j=4)
    (g : lineSum A gap i≤1) : ∃ v w, Ends A i (o i) v w := by
  obtain ⟨v,w,p,q,z⟩ := other (o i)
  have b := pin H D x
  have d := off_anchor H D x v p
  have e := off_anchor H D x w q
  have u := balance H i
  rw [scale,ite_eq_right D.ir,ite_eq_right D.is',row2,lineSum,perm3 _ p q z] at u
  rw [lineSum,perm3 _ p q z] at g
  have high : 7≤C (restrictList A i (o i)) 2 := by
    have t := small (restrict_double H.double i (o i)) (H.free_cut D.is' _).1
    have := mod32 (restrict_double H.double i (o i))
    have := (H.free_cut D.is' (o i)).1
    by_cases b' : C (restrictList A i (o i)) 2=6 <;> omega
  have mv := Merlin.three_lines (restrict_double H.double i v) (H.free_cut D.is' _).1 d
  have mw := Merlin.three_lines (restrict_double H.double i w) (H.free_cut D.is' _).1 e
  by_cases a : gap (restrictList A i w)=0
  · exact ⟨v,w,p,q,z,b,d,e,by unfold rankAt; omega,by unfold rankAt; omega,
      by unfold rankAt; omega,a⟩
  · exact ⟨w,v,q,p,z.symm,b,e,d,by unfold rankAt; omega,by unfold rankAt; omega,
      by unfold rankAt; omega,by omega⟩

theorem stop {P : Z → Nat} (t : Fresh P) (e : P v=0) (w : Z) : P w=0 := by
  have := t.test v; have := t.test w; omega

theorem after_four {P : Z → Nat} {u : Z} (t : Fresh P)
    (a : v≠u) (b : w≠u) (c : v≠w) (e : P v=4) : 2≤P u ∧ P u+P w=6 := by
  rcases t with ⟨_,f⟩|⟨x,f⟩
  · have := f v; omega
  have y := f u; rw [perm3 _ a b c] at x; omega

theorem before_eight (H : Arms A s r o) (D : Layout A i j k l r s)
    (E : Ends A i (o i) v w) :
    edge A i k l v=0 ∧ edge A i r s v=0 ∧
    ((edge A i k r v=4 ∧ edge A i k s v=0 ∧ edge A i l r v=0 ∧ edge A i l s v=4) ∨
      (edge A i k r v=0 ∧ edge A i k s v=4 ∧ edge A i l r v=4 ∧ edge A i l s v=0)) := by
  obtain ⟨a,c,x,y,z,F⟩ := picture H D v
  rw [ite_eq_right E.vu] at F
  apply read_eight F (restrict_double H.double i v) (H.free_cut D.is' v).1 E.left E.eight
  have t := H.fixed ⟨D.ir,D.is',D.rs⟩ D.right
  rw [H.stem] at t
  exact Nat.le_trans (sum3ge _ v) (Nat.le_of_eq t)

end Ternary.Osprey
