import Ternary.CanaryTrial

/-! Only seven leading letters and unordered pairs of followers are needed. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest actual outside inside
  focus second_frame)
open Spruce (Rib)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {s i j k l : Fin 5}
variable {p q x y z : Seat}
def pool (x : Seat) := bank.filter fun u => decide (rating u≤rating x)

def rowOK (f : Test) (x : Seat) : List Seat → Bool
  | [] => true
  | y::ys => (y::ys).all (unpack f x y)

def scan (f : Test) (x : Seat) : Nat → List Seat → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, y::ys => rowOK f x (y::ys) && scan f x n ys

def group (f : Test) (x : Seat) (a n : Nat) := scan f x n ((pool x).drop a)

theorem split_scan (f : Test) (x : Seat) (a b : Nat) (l : List Seat) :
    scan f x (a+b) l=(scan f x a l && scan f x b (l.drop a)) := by
  induction a generalizing l with
  | zero => simp [scan]
  | succ a ih =>
    cases l with
    | nil => cases b <;> simp [scan]
    | cons y ys => simp [scan,Nat.succ_add,ih,Bool.and_assoc]

theorem link {f : Test} {a b c : Nat}
    (u : group f x a b=true) (v : group f x (a+b) c=true) :
    group f x a (b+c)=true := by
  unfold group at *
  rw [split_scan,List.drop_drop,u,v,Bool.and_self]

theorem use_scan {f : Test} {p q : Seat} {r : End4} {n : Nat} {l : List Seat}
    (m : Meet p q x y z) (h : Choice p q r)
    (a : y∈l) (b : z∈l) (e : l.length≤n) (t : scan f x n l=true) :
    f p q r=true := by
  induction l generalizing n with
  | nil => simp at a
  | cons w ws ih =>
    cases n with
    | zero => simp at e
    | succ n =>
      rw [scan,rowOK,Bool.and_eq_true] at t
      have u := List.all_eq_true.mp t.1
      rcases List.mem_cons.mp a with d|a₀
      · subst w; exact use_unpack m h (u z b)
      rcases List.mem_cons.mp b with d|b₀
      · subst w; exact use_unpack m.flip h (u y a)
      exact ih a₀ b₀ (Nat.le_of_succ_le_succ e) t.2

theorem best_trial (h : Thin L) (v : ¬ Level L) :
    ∃ s i j k l x y z, Trial L s i j k l x y z ∧ x∈seeds ∧ y∈pool x ∧ z∈pool x := by
  let P (n : Nat) := ∃ s i j k l x y z, Trial L s i j k l x y z ∧ n=rating x
  have ne : ∃ n, P n := by
    apply Classical.byContradiction
    intro none
    apply v
    intro s i j k l fr e
    obtain ⟨x,y,z,m,a,b,c⟩ := (passage h.double fr).tidy e
    exact none ⟨_,s,i,j,k,l,x,y,z,⟨fr,m,a,b,c⟩,rfl⟩
  have bd : ∀ n, P n → n≤100000000000 := by
    rintro _ ⟨_,_,_,_,_,_,_,_,_,rfl⟩
    exact Nat.sub_le _ _
  obtain ⟨_,⟨s,i,j,k,l,x,y,z,t,rfl⟩,hi⟩ := Albatross.best P ne bd
  have good {a b c d e u v w} (r : Trial L a b c d e u v w) : rating u≤rating x :=
    hi _ ⟨a,b,c,d,e,u,v,w,r,rfl⟩
  exact ⟨s,i,j,k,l,x,y,z,t,seeded t.first (decide_eq_true
    ⟨good t.move0,good t.move1,good t.move2⟩),
    List.mem_filter.mpr ⟨t.second,decide_eq_true (good t.turn)⟩,
    List.mem_filter.mpr ⟨t.third,decide_eq_true (good t.turn.turn)⟩⟩

theorem perfect {f : Test} (h : Thin L) (v : ¬ Level L)
    (ok : ∀ x∈seeds, group f x 0 73=true) :
    ∃ s i j k l, Five s i j k l ∧ f (old L i j k l) (fresh L s i j k l) (back L i j k l)=true := by
  obtain ⟨s,i,j,k,l,x,y,z,t,kx,ky,kz⟩ := best_trial h v
  have u : (pool x).length≤73 := Nat.le_trans (List.length_filter_le _ _) (show bank.length≤73 by decide)
  exact ⟨s,i,j,k,l,t.fr,use_scan t.hit (choice h t.fr (pick_low h.double t.price))
    ky kz u (ok x kx)⟩

end Ternary.Canary
