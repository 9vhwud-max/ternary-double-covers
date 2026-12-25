import Ternary.CanaryCheap

/-! Assign the four unseen triples with a fixed total and four upper bounds. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
variable {r : End4}

def none4 : End4 := ⟨0,0,0,0⟩

def need (p q : Seat) := (250-G p q none4)/8

def cap0 (p q : Seat) (t : Nat) :=
  (paid (ext0 p q) (inc0 p q none4)+8*t-paid p q)/8

def cap1 (p q : Seat) (t : Nat) :=
  (paid (ext1 p q) (inc1 p q none4)+8*t-paid p q)/8

def cap2 (p q : Seat) (t : Nat) :=
  (paid (ext2 p q) (inc2 p q none4)+8*t-paid p q)/8

def cap3 (p q : Seat) (t : Nat) :=
  (paid (ext3 p q) (inc3 p q none4)+8*t-paid p q)/8

theorem need_eq (h : Choice p q r) : r.a+r.b+r.c+r.d=need p q := by
  have n := h.cost
  simp only [need,G,triples,mass,none4] at n ⊢
  omega

theorem limit0 (h : Choice p q r) : r.a≤cap0 p q (need p q) := by
  have n := h.first
  rw [cap0,← need_eq h]
  simp only [none4,paid,bill,price,card1,card2,inc0,ext0] at n ⊢
  omega

theorem limit1 (h : Choice p q r) : r.b≤cap1 p q (need p q) := by
  have n := h.second
  rw [cap1,← need_eq h]
  simp only [none4,paid,bill,price,card1,card2,inc1,ext1] at n ⊢
  omega

theorem limit2 (h : Choice p q r) : r.c≤cap2 p q (need p q) := by
  have n := h.third
  rw [cap2,← need_eq h]
  simp only [none4,paid,bill,price,card1,card2,inc2,ext2] at n ⊢
  omega

theorem limit3 (h : Choice p q r) : r.d≤cap3 p q (need p q) := by
  have n := h.fourth
  rw [cap3,← need_eq h]
  simp only [none4,paid,bill,price,card1,card2,inc3,ext3] at n ⊢
  omega

def restOK (p q : Seat) (r : End4) :=
  cheap (ext0 p q) (inc0 p q r) &&
  cheap (ext1 p q) (inc1 p q r) &&
  cheap (ext2 p q) (inc2 p q r) &&
  cheap (ext3 p q) (inc3 p q r) &&
  gate (ext0 p q) (inc0 p q r) &&
  gate (ext1 p q) (inc1 p q r) &&
  gate (ext2 p q) (inc2 p q r) &&
  gate (ext3 p q) (inc3 p q r)

abbrev Test := Seat → Seat → End4 → Bool

def probe (f : Test) (p q : Seat) :=
  let t := need p q
  decide (250<G p q none4) || !support p q || !degreeOK p q ||
  Xylem.over t (cap0 p q t) (cap1 p q t) (cap2 p q t) (cap3 p q t) fun a b c d =>
    let r : End4 := ⟨a,b,c,d⟩
    !restOK p q r || f p q r

theorem use_probe {f : Test} (h : Choice p q r) (u : probe f p q=true) :
    f p q r=true := by
  have l : ¬250<G p q none4 := by
    have v := h.cost
    simp only [G,triples,mass,none4] at v ⊢; omega
  simp only [probe,decide_eq_false l,h.edges,h.degrees,Bool.not_true,Bool.false_or] at u
  have k := Xylem.over_use u (need_eq h) (limit0 h) (limit1 h) (limit2 h) (limit3 h)
  have y : restOK p q r=true := by
    simp only [restOK,h.cuts.u.cheap_ok,h.cuts.v.cheap_ok,h.cuts.w.cheap_ok,h.cuts.z.cheap_ok,
      h.cuts.u.tested,h.cuts.v.tested,h.cuts.w.tested,h.cuts.z.tested,Bool.and_self]
  exact Albatross.pass k y

end Ternary.Canary
