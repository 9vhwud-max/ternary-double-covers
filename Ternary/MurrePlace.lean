import Ternary.MurreSites

/-! Allocate at most one original box per auxiliary site and recover the ordered list. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

/-- Delete all auxiliary coordinates, discarding exactly the occurrences
which had a pair side on any of them. This remembers order and repetitions. -/
def strip (d k : Nat) (L : List (Box (d+k))) : List (Box d) :=
  L.filterMap fun z => if pairs (pref d k z) = 0 then some (suffix d k z) else none

theorem strip_join (d k : Nat) (A B : List (Box (d+k))) :
    strip d k (A ++ B) = strip d k A ++ strip d k B := by
  simp [strip]

theorem strip_good (p : Point k) (a : Box d) (A : List (Box (d+k))) :
    strip d k (glue (site p) a :: A) = a :: strip d k A := by
  simp [strip,pref_glue,suffix_glue,narrow]

theorem strip_bad (z : Box k) (h : pairs z = 1) (a : Box d) (A : List (Box (d+k))) :
    strip d k (glue z a :: A) = strip d k A := by
  simp [strip,pref_glue,h]

def place : List (Point k) → List (Box d) → List (Box (d+k))
  | _,[] => []
  | [],_::_ => []
  | p::P,a::A => glue (site p) a :: place P A

theorem strip_place (P : List (Point k)) (A : List (Box d)) (h : A.length ≤ P.length) :
    strip d k (place P A) = A := by
  induction P generalizing A with
  | nil =>
    have : A = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst A; rfl
  | cons p P ih =>
    cases A with
    | nil => rfl
    | cons a A =>
      rw [place,strip_good,ih A (by simpa using h)]

theorem tally_head (b : Box d) (A : List (Box d)) (x : Point d) :
    tally (b::A) x = hit b x + tally A x := total_cons b A (fun z => hit z x)

theorem cap (P : List (Point k)) (A : List (Box d)) (x : Point k) (y : Point d) :
    tally (place P A) (glue x y) ≤ total P (fun p => pin p x) := by
  induction P generalizing A with
  | nil => cases A <;> exact Nat.le_refl 0
  | cons p P ih =>
    cases A with
    | nil => exact Nat.zero_le _
    | cons a A =>
      rw [place,tally_head,hit_glue,total_cons]
      exact Nat.add_le_add (by rcases hit_cases a y with h|h <;> simp [h,pin]) (ih A)

theorem place_sum (P : List (Point k)) (A : List (Box d)) (h : A.length ≤ P.length)
    (y : Point d) :
    weight (fun x => tally (place P A) (glue x y)) = tally A y := by
  induction A generalizing P with
  | nil => simp [place,weight,tally,total_const]
  | cons a A ih =>
    cases P with
    | nil => simp at h
    | cons p P =>
      simp only [place,tally_head,hit_glue]
      have g : total (grid k) (fun x => hit (site p) x * hit a y) = hit a y := by
        simp only [Nat.mul_comm _ (hit a y)]
        rw [total_scale,show total (grid k) (hit (site p)) = 1 from site_sum p,Nat.mul_one]
      rw [weight,total_plus,g]
      exact congrArg (fun t => hit a y + t) (ih P (by simpa using h))

end Ternary.Murre
