import Ternary.HalfcollarOrder

/-! The other two columns are forced pointwise by the side choice. -/
namespace Ternary.Halfcollar
open Lower Chart
set_option maxHeartbeats 4840000
set_option maxRecDepth 4846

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

theorem coefficients {a b c e : Nat} (n : s≠t)
    (i : a≤1) (j : b≤1) (k : c≤1) (l : e≤1)
    (h : ∀ v, (s.hit v*a+t.hit v*b)%2=(s.hit v*c+t.hit v*e)%2) :
    a=c ∧ b=e := by
  have m : ∃ v, s.hit v≠t.hit v := by
    apply Classical.byContradiction
    intro w
    exact n (side_equal _ _ (fun v => Classical.byContradiction (fun u => w ⟨v,u⟩)))
  obtain ⟨v,w⟩ := m
  have hh := h v
  rcases side_bit s v with x|x
  · have y := (side_bit t v).resolve_left (x ▸ Ne.symm w)
    rw [x,y] at hh
    have r : b=e := by omega
    obtain ⟨z,g⟩ := nonempty_side s
    have q := h z
    rw [g,r] at q
    exact ⟨by omega,r⟩
  · have y := (side_bit t v).resolve_right (x ▸ Ne.symm w)
    rw [x,y] at hh
    have r : a=c := by omega
    obtain ⟨z,g⟩ := nonempty_side t
    have q := h z
    rw [g,r] at q
    exact ⟨r,by omega⟩

theorem hit_small (a : Box d) (p : Point d) : hit a p≤1 := by
  have := CometCore.hitBit a p
  omega

theorem exact_rows (q : Same s a t b s c t f) (n : s≠t) (p : Point d) :
    hit a p=hit c p ∧ hit b p=hit f p :=
  coefficients n (hit_small _ _) (hit_small _ _) (hit_small _ _) (hit_small _ _)
    (fun j => q j p)

theorem transformed (q : Same s a t b s c w f) (n : s≠t) (e : SumSide s t w) (p : Point d) :
    (hit a p+hit b p)%2=hit c p ∧ hit b p=hit f p := by
  have h (j) : (s.hit j*hit a p+t.hit j*hit b p)%2=
      (s.hit j*((hit c p+hit f p)%2)+t.hit j*hit f p)%2 := by
    rw [q,←e]
    rcases side_bit s j with x|x <;> rcases side_bit t j with y|y <;>
      simp only [x,y,Nat.zero_mul,Nat.one_mul] <;> omega
  obtain ⟨x,y⟩ := coefficients n (hit_small _ _) (hit_small _ _) (by omega) (hit_small _ _) h
  have := hit_small c p
  exact ⟨by omega,y⟩

end Ternary.Halfcollar
