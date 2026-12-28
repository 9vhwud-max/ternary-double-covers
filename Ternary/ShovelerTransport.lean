import Ternary.ShovelerRoll

/-! All tests transfer through the cyclic shift. -/
namespace Ternary.Shoveler
open Lower Chart
set_option maxHeartbeats 2630000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
theorem sn_stars (w : Window d) (u : Cut) :
    Fulmar.stars (sn w u)=Fulmar.stars (show Window (d+1) from (u,w)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have j := ih w.2
    cases u <;> cases p : w.1 <;> simp [sn,p,Fulmar.stars] at j ⊢ <;> omega

theorem roll_total (B : List (Box (d+2))) (y u : Cut) (w : Window d) :
    total (rolled B) (vol (d:=d+2) (y,sn w u))=total B (vol (d:=d+2) (y,u,w)) ∧
    hits (rolled B) (y,sn w u)=hits B (y,u,w) := by
  have z (b : Box (d+2)) :
      vol (d:=d+2) (y,sn w u) (roll b)=vol (d:=d+2) (y,u,w) b := by
    change overlap y b.1 * vol (sn w u) (sn b.2.2 b.2.1)=
      overlap y b.1 * (overlap u b.2.1 * vol w b.2.2)
    rw [sn_vol,Nat.mul_comm (vol w b.2.2)]
  have m (b : Box (d+2)) : mark (d:=d+2) (y,sn w u) (roll b)=
      mark (d:=d+2) (y,u,w) b := by unfold mark;rw [z]
  induction B with
  | nil => exact ⟨rfl,rfl⟩
  | cons b B ih =>
    unfold hits at ih ⊢
    change total (roll b::rolled B) _=_ ∧ total (roll b::rolled B) _=_
    simp only [total_cons,z,m,ih.1,ih.2,and_self]

theorem rolled_even (p : Even B) : Even (rolled B) := by
  rintro ⟨y,x⟩
  obtain ⟨w,u,rfl⟩ := finish (d:=d) x
  rw [(roll_total B y u w).1]
  exact p _

theorem rolled_test (h : Covers B P T) : Covers (rolled B) (rolled P) T := by
  intro y x g
  obtain ⟨w,u,rfl⟩ := finish (d:=d) x
  rw [sn_stars] at g
  unfold paidAt bit
  rw [(roll_total B y u w).2,(roll_total P y u w).2,(roll_total B y u w).1]
  exact h y (u,w) g

end Ternary.Shoveler
