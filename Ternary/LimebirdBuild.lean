import Ternary.GreywingSurplus

/-! Attain the coefficient totals on just one coordinate. -/
namespace Ternary.Limebird
open Cycle Lift
set_option maxHeartbeats 6900000
set_option maxRecDepth 6906

open Rustywing Amberwing Sandwing Waterdove Moonlark Icewing Riverlark Firewing Frostbird
variable {d k : Nat} {x y : Pt} {g : Table}
open Starjay
open Greywing

def start (b : Nat) (a : Hue) : Nat := if a=0 then b else 0

def oneAxis (d u v : Nat) : Weights := (u,v)::List.replicate d (0,0)

theorem totals (d b u v : Nat) :
    tri (start b)=b ∧ plus (oneAxis d u v)=u ∧ minus (oneAxis d u v)=v := by
  have e : tri (start b)=b := by simp [tri,start]
  have z : (List.replicate d 0).sum = (0:Nat) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ,List.sum_cons,ih]
  simp [e,oneAxis,plus,minus,z]

theorem exhibit (d b u v : Nat) :
    ∃ A : List (Box (d+1)), CanonicalList A ∧ (∀ x, tally A x=b+u+2*v) ∧
       A.length=2^d*(2*b+3*u+3*v) := by
  have aux : ∀ ws : Weights, ws.length=d+1 → plus ws=u → minus ws=v →
      ∃ A : List (Box (d+1)), CanonicalList A ∧ (∀ x, tally A x=b+u+2*v) ∧
       A.length=2^d*(2*b+3*u+3*v) := by
    intro ws l u1 v1
    let A := book (start b) ws
    have c : CanonicalList A := by
      intro w e
      exact flat _ _ _ (List.mem_map.mpr ⟨w,e,rfl⟩)
    have m : ∀ x, tally A x=b+u+2*v := by
      intro x
      unfold A
      rw [realize _ _ (by omega),weight,(totals d b u v).1,u1,v1]
    have s : A.length=2^d*(2*b+3*u+3*v) := by
      have e := book_size (start b) ws
      rw [show 2^ws.length=2^(d+1) by rw [l],Nat.pow_succ,(totals d b u v).1,u1,v1] at e
      unfold A
      grind
    have r : ∃ R : List (Box ws.length), CanonicalList R ∧ (∀ x, tally R x=b+u+2*v) ∧
        R.length=2^d*(2*b+3*u+3*v) := ⟨A,c,m,s⟩
    rwa [l] at r
  exact aux (oneAxis d u v) (by simp [oneAxis]) (totals d b u v).2.1 (totals d b u v).2.2

end Ternary.Limebird
