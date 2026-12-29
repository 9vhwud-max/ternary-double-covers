import Ternary.BlackbunIdentity

/-! Realise each proposed mask by intersecting two physical products. -/
namespace Ternary.Blackbun
open Lower Chart
set_option maxHeartbeats 4860000
set_option maxRecDepth 4866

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
open Rivertern

/-- A list of at most n actual masks, evaluated after reinserting a chosen slot. -/
def Tile (i : Fin (d+1)) (n : Nat) (F : Fin 3 → Fin 3 → Point d → Nat) :=
  ∃ D : List (Box (d+2)), D.length≤n ∧
    ∀ v j p, tally D (v,extendAt p i j)=F v j p

theorem Tile.sum {F G : Fin 3 → Fin 3 → Point d → Nat} {n m : Nat}
    (x : Tile i n F) (y : Tile i m G) :
    Tile i (n+m) (fun v j p => F v j p+G v j p) := by
  obtain ⟨A,u,f⟩ := x
  obtain ⟨B,w,g⟩ := y
  refine ⟨A++B,by rw [List.length_append];omega,fun v j p => ?_⟩
  have h : tally (A++B) (v,extendAt p i j)=tally A (v,extendAt p i j)+
      tally B (v,extendAt p i j) := by simp [tally]
  rw [h,f,g]

theorem meet_tile (i : Fin (d+1)) (h k s t : Side) (a b : Box d) :
    Tile i 1 (fun v j p => (h.hit v*k.hit v)*((s.hit j*t.hit j)*(hit a p*hit b p))) := by
  let l : Box (d+2) := (h,extendAt a i s)
  let m : Box (d+2) := (k,extendAt b i t)
  obtain ⟨A,u,f⟩ := row_cells l [m]
  have w : A.length≤1 := by
    rw [u,total_cons,adj]
    change (if live l m then 1 else 0)+0≤1
    split <;> decide
  refine ⟨A,w,fun v j p => ?_⟩
  refine (f (v,extendAt p i j)).trans ?_
  change h.hit v*hit (extendAt a i s) (extendAt p i j)*
      (k.hit v*hit (extendAt b i t) (extendAt p i j))=(h.hit v*k.hit v)*((s.hit j*t.hit j)*(hit a p*hit b p))
  rw [together,together]
  ac_rfl

theorem side_self (h : Side) (v : Fin 3) : h.hit v*h.hit v=h.hit v := by
  rcases side_bit h v with e|e <;> rw [e] <;> rfl

theorem box_self (a : Box d) (p : Point d) : hit a p*hit a p=hit a p := by
  rcases CometCore.hitBit a p with e|e <;> rw [e] <;> rfl

theorem head_tile (i : Fin (d+1)) (h k s : Side) (a : Box d) :
    Tile i 1 (fun v j p => (h.hit v*k.hit v)*(s.hit j*hit a p)) := by
  simpa only [side_self,box_self] using meet_tile i h k s s a a

theorem side_tile (i : Fin (d+1)) (h s t : Side) (a : Box d) :
    Tile i 1 (fun v j p => h.hit v*((s.hit j*t.hit j)*hit a p)) := by
  simpa only [side_self,box_self] using meet_tile i h h s t a a

theorem box_tile (i : Fin (d+1)) (h s : Side) (a b : Box d) :
    Tile i 1 (fun v j p => h.hit v*(s.hit j*(hit a p*hit b p))) := by
  simpa only [side_self] using meet_tile i h h s s a b

end Ternary.Blackbun
