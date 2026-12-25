import Ternary.GodwitBlend

/-! Half charges for small sheets and a two-unit cap for each projection. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def bill (h : Nat) := if h<5 then 0 else if h<12 then 1 else 2

theorem bill_cap (h) : bill h≤2 := by unfold bill; split <;> first | omega | split <;> omega

theorem bill_limit (h) : h ≤ 4 ∨ bill h ≥ 1 := by unfold bill; split <;> first | omega | split <;> omega

theorem single (x y z : Nat)
    (a : x=0 ∨ x=4 ∨ x=6) (b : y=0 ∨ y=4 ∨ y=6) (c : z=0 ∨ z=4 ∨ z=6)
    (l : 4 ≤ x+y+z) (u : x ≤ 4+y+z) (v : y≤4+x+z) (w : z≤4+x+y)
    (xy : x=6 → y=6 → False) (xz : x=6 → z=6 → False) (yz : y=6 → z=6 → False) :
    bill (x+y+z)+1 ≤ on x+on y+on z := by
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    rcases c with rfl|rfl|rfl <;> simp_all [bill,on]

theorem small_three {u v w a b c q : Nat}
    (s : u+v+w=5+2*q)
    (x' : a+2≤u ∨ a=0) (y' : b+2≤v ∨ b=0) (z' : c+2≤w ∨ c=0)
    (r : a≤3) (t : b≤3) (l : c≤3) (qq : q≤4) :
    5*(a+b+c) ≤ 6*q+15 := by
  rcases x' with h|h <;> rcases y' with g|g <;> rcases z' with f|f <;> omega

theorem bill_lower (h : Nat) : 12≤h ↔ bill h=2 := by
  unfold bill; split <;> first | omega | split <;> omega

theorem section_count {m u v w x y z : Nat}
    (s : u+v+w=5+2*m) (q : m≤4)
    (a : 6≤u) (b : 6≤v) (t : w=0 ∨ 2≤w)
    (i : x≤6) (j : y≤6) (k : w=0 → z=0)
    (p : bill (x+y+z)=2) :
    m=4 ∧ u+v=13 ∧ w=0 ∧ x=6 ∧ y=6 := by
  rw [←bill_lower] at p; omega

theorem Sheet.zero (H : Sheet L F i j k) (z : total L F=0) :
    area L F i j=0 := by have := H.unit; omega

theorem Sheet.not_one (H : Sheet L F i j k) : total L F=0 ∨ 2≤total L F := by
  have a (v w) : face L F i j v w = 0 ∨ 2≤face L F i j v w := by
    have := H.odd (v:=v) (w:=w); omega
  have b (v) : freqAt L F i v=0 ∨ 2≤freqAt L F i v := by
    have := a v 0; have := a v 1; have := a v 2
    have := face_sub L F i j v 0; have := face_sub L F i j v 1; have := face_sub L F i j v 2
    have r := face_sum L F i j v 1 H.b
    unfold sum3 at r; omega
  have := b 0; have := b 1; have := b 2
  have := freq_sub L F i 0; have := freq_sub L F i 1; have := freq_sub L F i 2
  have t := mass_at L F i 1 H.a
  unfold sum3 at t; omega

theorem pulse_le (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) :
    pulse L F i j k ≤ 3 := by
  unfold pulse; have := on_bit (area L F i j)
  have := on_bit (area L F i k); have := on_bit (area L F j k)
  omega

end Ternary.Godwit
