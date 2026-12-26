import Ternary.GannetProbe

/-! Count every occurrence once, including a box of price two. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

/-- The flag is true for an occurrence from the double-price list. -/
abbrev Item (d : Nat) := Box d × Bool

def price (a : Item d) : Int := if a.2 then 2 else 1

def tag (S M : List (Box d)) : List (Item d) :=
  S.map (fun b => (b,false)) ++ M.map (fun b => (b,true))

def zsum {α : Type} (L : List α) (f : α → Int) := (L.map f).sum

theorem zsum_cons {α : Type} (L : List α) (a : α) (f : α → Int) :
    zsum (a::L) f = f a + zsum L f := by simp [zsum]

def Covers (L : List (Item d)) :=
  ∀ x, zsum L (fun b => price b * hit b.1 x) = 2

theorem tag_len (S M : List (Box d)) : (tag S M).length = S.length+M.length := by
  simp [tag]

theorem tag_sum (B : List (Box d)) (x : Point d) (u : Bool) :
    zsum (B.map (fun b => (b,u))) (fun a => price a * hit a.1 x) =
    (if u then (2 : Int) else 1) * tally B x := by
  induction B with
  | nil => simp [zsum,tally]
  | cons b B ih =>
    rw [List.map_cons,zsum_cons,ih]
    simp only [tally,List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add,price]

theorem tag_covers {S M : List (Box d)} (h : DawnMix.Mixed S M) :
    Covers (tag S M) := by
  intro x
  rw [tag,zsum,List.map_append,List.sum_append]
  have ht := tag_sum S x false
  have hu := tag_sum M x true
  simp only [zsum,ite_true,Bool.false_eq_true,ite_false] at ht hu
  rw [ht,hu]
  have := h x
  omega

theorem test_list {t : Test d} (h : norm t) (L : List (Item d)) :
    testSum t (fun x => zsum L (fun b => price b * hit b.1 x)) =
      zsum L (fun b => price b * score t b.1) := by
  induction L with
  | nil => simp [zsum,test_const h]
  | cons b L ih =>
    simp only [zsum_cons]
    rw [test_linear t (price b) (fun x => hit b.1 x)
      (fun x => zsum L (fun a => price a * hit a.1 x)),test_box h,ih]

theorem probe_sum {t : Test d} (ht : norm t) {L : List (Item d)} (h : Covers L) :
    zsum L (fun b => price b * score t b.1) = 2 := by
  rw [←test_list ht]
  have hh (x : Point d) := h x
  simp only [hh,test_const ht]

end Ternary.Gannet
