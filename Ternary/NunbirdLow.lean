import Ternary.NunbirdBroad

/-! Arbitrary panel low bits cost one ledger entry. -/
namespace Ternary.Nunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
variable {s : Pattern d}

theorem low_test (h : Panel P) : Ledger (firstBit P) 1 False := by
  have k := fitting h
  let r := shape P
  have t (z : Pattern 3) := bound k z
  have s : ∃ a l b q : Nat, a+l+b+q≤1 ∧
      cap r t0≤a ∧ cap r t1+cap r t2+cap r t3≤3*a+2*l ∧
      cap r t4+cap r t5+cap r t6≤3*a+4*l+6*b ∧ cap r t7≤a+2*l+6*b+18*q := by
    obtain ⟨x,y,z,⟨⟩⟩ := r
    cases x <;> cases y <;> cases z
    · exact ⟨1,0,0,0,by decide⟩
    · exact ⟨0,1,0,0,by decide⟩
    · exact ⟨0,1,0,0,by decide⟩
    · exact ⟨0,0,1,0,by decide⟩
    · exact ⟨0,1,0,0,by decide⟩
    · exact ⟨0,0,1,0,by decide⟩
    · exact ⟨0,0,1,0,by decide⟩
    exact ⟨0,0,0,1,by decide⟩
  obtain ⟨a,l,b,q,k,e,i,j,m⟩ := s
  exact ⟨a,l,b,q,k,Nat.le_trans (t _) e,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (t _) (t _)) (t _)) i,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (t _) (t _)) (t _)) j,
    Nat.le_trans (t _) m,False.elim⟩

end Ternary.Nunbird
