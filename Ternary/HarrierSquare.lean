import Ternary.HarrierAxes

/-! A finite obstruction to weak packets in the three coupled four-vertex graphs. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis
open Myrtle
variable {A : List (Box 6)} {B : List (Box 5)}


structure Square (p q u r s t : Z → Nat) : Prop where
  sum : sum3 (fun v => p v + q v + u v + r v + s v + t v)=28
  cap : ∀ v, p v + q v + u v + r v + s v + t v ≤ 10
  unit : ∀ v, p v≠1 ∧ q v≠1
  heavy : ∀ v,
    (3≤p v ∨ 3≤u v ∨ 3≤r v) ∧
    (3≤p v ∨ 3≤s v ∨ 3≤t v) ∧
    (3≤q v ∨ 3≤u v ∨ 3≤s v) ∧
    (3≤q v ∨ 3≤r v ∨ 3≤t v)

def Fresh (u : Z → Nat) := (sum3 u=0 ∧ ∀ v, u v=0) ∨
    (sum3 u=10 ∧ ∀ v, 2≤u v ∧ u v≤4)

variable {P Q U R S T : Z → Nat}

theorem four_only (a : sum3 P=4) (b : ∀ v, P v≠1) (v : Z) : 3≤P v → 4≤P v := by
  obtain ⟨y,z,vy,vz,yz⟩ := other v
  rw [perm3 _ vy vz yz] at a
  have := b y; have := b z
  omega

theorem Fresh.test (r : Fresh U) (v : Z) :
    sum3 U=0 ∧ U v=0 ∨ sum3 U=10 ∧ 2≤U v ∧ U v≤4 :=
  r.elim (fun e => .inl ⟨e.1,e.2 v⟩) (fun e => .inr ⟨e.1,e.2 v⟩)

theorem Square.thick (A : Square P Q U R S T) (p : sum3 P=4) (q : sum3 Q=4)
    (u : Fresh U) (r : Fresh R) (s : Fresh S) (t : Fresh T)
    (v : Z) : U v≠2 := by
  have n : sum3 P+sum3 Q+sum3 U+sum3 R+sum3 S+sum3 T=28 := by
    have h := A.sum
    simp only [sum3] at h ⊢; omega
  have a := four_only p (fun w => (A.unit w).1) v
  have b := four_only q (fun w => (A.unit w).2) v
  have c := A.cap v; have h := A.heavy v
  have := u.test v; have := r.test v; have := s.test v; have := t.test v
  omega

end Ternary.Harrier
