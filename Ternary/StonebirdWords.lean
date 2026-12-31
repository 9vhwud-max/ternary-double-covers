import Ternary.DodoObstruction

/-! Listing a fixed ordered profile by first letter. -/
namespace Ternary.Stonebird
open Cycle Lift
set_option maxHeartbeats 6680000
set_option maxRecDepth 6686

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo

def ways : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_ => 1
  | d+1,i,j,k =>
    (if 0<i then ways d (i-1) j k else 0) +
    (if 0<j then ways d i (j-1) k else 0) +
    (if 0<k then ways d i j (k-1) else 0)

def branch (a : Hue) (r : Nat) (X : List Pt) :=
  if 0<r then X.map (List.cons a) else []

def words : Nat → Nat → Nat → Nat → List Pt
  | 0,_,_,_ => [[]]
  | d+1,i,j,k =>
    branch 0 i (words d (i-1) j k) ++
    branch 1 j (words d i (j-1) k) ++
    branch 2 k (words d i j (k-1))

theorem branch_size (a : Hue) (r : Nat) (X : List Pt) :
    (branch a r X).length = if 0<r then X.length else 0 := by
  unfold branch
  split <;> simp

theorem total (d i j k : Nat) : (words d i j k).length = ways d i j k := by
  induction d generalizing i j k with
  | zero => rfl
  | succ d ih =>
    simp only [words,ways,List.length_append,branch_size,ih]

theorem pick {a : Hue} {r : Nat} {X : List Pt} {x : Pt} (p : x∈branch a r X) :
    0<r ∧ ∃ y ∈ X, a::y=x := by
  unfold branch at p
  split at p
  · rename_i t
    exact ⟨t,List.mem_map.mp p⟩
  · cases p

theorem histogram {d i j k : Nat} (e : i+j+k=d) :
    ∀ x∈words d i j k, Profile i j k x := by
  induction d generalizing i j k with
  | zero =>
    intro x h
    have t : x=[] := by simpa [words] using h
    subst x
    simp [Profile]
    omega
  | succ d ih =>
    intro x h
    simp only [words,List.mem_append] at h
    rcases h with (h|h)|h
    · obtain ⟨u,y,m,rfl⟩ := pick h
      have q := ih (i:=i-1) (j:=j) (k:=k) (by omega) y m
      simp [Profile] at q ⊢
      omega
    · obtain ⟨u,y,m,rfl⟩ := pick h
      have q := ih (i:=i) (j:=j-1) (k:=k) (by omega) y m
      simp [Profile] at q ⊢
      omega
    · obtain ⟨u,y,m,rfl⟩ := pick h
      have q := ih (i:=i) (j:=j) (k:=k-1) (by omega) y m
      simp [Profile] at q ⊢
      omega

end Ternary.Stonebird
