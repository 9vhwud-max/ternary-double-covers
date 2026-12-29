import Ternary.RiverternForm

/-! A disjoint set of terms cannot repeat the original representation. -/
namespace Ternary.Rivertern
open Lower Chart
set_option maxHeartbeats 4850000
set_option maxRecDepth 4856

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar

def Changed (i : Fin (d+1)) (l m : Box (d+1)) (s : Side) (a : Box d) (t : Side) (b : Box d) :=
  ∃ (z : Side) (g : Box d), SumSide s t z ∧ SumBox a b g ∧
    (Form i l m s g z b ∨ Form i l m t g z a)

theorem Changed.reverse (e : Changed i l m s a t b) : Changed i m l s a t b := by
  obtain ⟨z,g,u,v,w⟩ := e
  exact ⟨z,g,u,v,w.imp Form.reverse Form.reverse⟩

theorem ordered_change (h : Same s a t b u c w f) (p : s≠t) (e : Ordered s t u w)
    (j : Term i l u c) (k : Term i m w f) (q : ¬ Term i l s a) :
    Changed i l m s a t b := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,v⟩|⟨rfl,v⟩
  · exact False.elim (q (j.replace (fun x => (exact_rows h p x).1.symm)))
  · have g := transformed h p v
    exact ⟨_,_,v,fun x => (g x).1,.inl (.inl ⟨j,k.replace (fun x => (g x).2.symm)⟩)⟩
  · have g := transformed h.reverse_first (Ne.symm p) (reverse_sum v)
    exact ⟨_,_,v,fun x => by rw [Nat.add_comm];exact (g x).1,
      .inr (.inl ⟨j,k.replace (fun x => (g x).2.symm)⟩)⟩

theorem replace_pair (h : ∀ p, tally [l,m] p%2=tally [n,r] p%2)
    (q : Separate [l,m] [n,r]) (e : Form i l m s a t b)
    (p : s≠t) (x : ¬∀ y, hit a y=hit b y) : Changed i n r s a t b := by
  have j := at_slot n i
  have k := at_slot r i
  have v : Same s a t b (axis n i) (shrink n i) (axis r i) (shrink r i) := by
    intro z y
    have d := h (extendAt y i z)
    have w : Form i n r (axis n i) (shrink n i) (axis r i) (shrink r i) :=
      .inl ⟨j,k⟩
    rwa [e.mass,w.mass] at d
  obtain ⟨l',u,w⟩ := e.witness
  have no (g) (hg : g∈[n,r]) (f : Term i g s a) : False :=
    q l' u g hg (w.agree f (fun _ => rfl))
  rcases ordered v p x with y|y
  · exact ordered_change v p y j k (no _ (by simp))
  · exact (ordered_change v.reverse_last p y k j (no _ (by simp))).reverse

end Ternary.Rivertern
