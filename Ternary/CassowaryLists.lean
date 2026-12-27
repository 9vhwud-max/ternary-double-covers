import Ternary.CassowaryPass

/-! Extracting the three omission classes with their actual lengths. -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
abbrev Family := Ink → List LetterPair

def size (T : Family) := sum3 fun i => (T i).length

def represents (F : Map3) (T : Family) : Prop :=
  ∀ (c a b : Ink), a≠c → b≠c → a≠b →
    ∀ x y, 2*F x y c=sheet (T a) x y+sheet (T b) x y

variable {α : Type} (u v w : α → Ink)

def groups : List α → Family
  | [] => fun _ => []
  | e::l => fun i =>
      if w e=i then (u e,v e)::groups l i else groups l i

theorem groups_size (l : List α) : size (groups u v w l)=l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [size,sum3] at ih ⊢
    rcases ink3 (w e) with h|h|h <;>
      simp [groups,h] <;> omega

theorem groups_page (l : List α) (a b c : Ink) (ac : a≠c) (bc : b≠c) (ab : a≠b)
    (x y : Ink) :
    pairs3 l u v w x y c=sheet (groups u v w l a) x y+sheet (groups u v w l b) x y := by
  have ht : ∀ i : Ink, i=a ∨ i=b ∨ i=c := by
    revert ac bc ab
    exact (show ∀ i j k : Ink, i≠k → j≠k → i≠j → ∀ d : Ink, d=i ∨ d=j ∨ d=k
      from by decide +kernel) a b c
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hp : pairs3 (e::l) u v w x y c=
        allow (u e) x*allow (v e) y*allow (w e) c+pairs3 l u v w x y c := by
      simp [pairs3,total]
    rw [hp,ih]
    rcases ht (w e) with z|z|z
    · simp only [groups,z,ite_true,ab,ite_false,sheet_cons,show allow a c=1 by simp [allow,ac]]
      simp [Nat.add_assoc]
    · simp only [groups,z,ite_true,Ne.symm ab,ite_false,sheet_cons,
        show allow b c=1 by simp [allow,bc]]
      simp [Nat.add_left_comm]
    simp [groups,z,Ne.symm ac,Ne.symm bc,allow]

variable {F : Map3} {T : Family} {l : List α}

theorem in_groups (h : ∀ x y z, 2*F x y z=pairs3 l u v w x y z) :
    represents F (groups u v w l) := fun c a b ac bc ab x y =>
  (h x y c).trans (groups_page u v w l a b c ac bc ab x y)

theorem represents.permute (h : represents F T) (s : Order3) :
    represents (change sameLabels sameLabels s F) (fun x => T (s.atOld x)) := by
  intro c a b f g j
  exact h _ _ _ (fun z => f (s.inj z)) (fun z => g (s.inj z)) (fun z => j (s.inj z))

theorem represents.parity (h : represents F T) (c a b : Ink)
    (ac : a≠c) (bc : b≠c) (ab : a≠b) : Shared (T a) (T b) := by
  unfold Shared
  funext x y
  have := h c a b ac bc ab x y
  unfold shade2; omega

theorem represents.page (h : represents F T) (c a b : Ink)
    (ac : a≠c) (bc : b≠c) (ab : a≠b) :
    pageZ F c=joinPage (sheet (T a)) (sheet (T b)) := by
  funext x y
  unfold pageZ joinPage
  rw [← h c a b ac bc ab x y]; omega

theorem represents.build (h : represents F T) :
    F=assemble (sheet (T 0)) (sheet (T 1)) (sheet (T 2)) := by
  funext x y z
  rcases ink3 z with rfl|rfl|rfl
  · exact congrFun (congrFun (h.page 0 1 2 (by decide) (by decide) (by decide)) x) y
  · exact congrFun (congrFun (h.page 1 2 0 (by decide) (by decide) (by decide)) x) y
  exact congrFun (congrFun (h.page 2 0 1 (by decide) (by decide) (by decide)) x) y

end Ternary.Cassowary
