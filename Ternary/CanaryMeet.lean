import Ternary.CanaryRules

/-! Conserve eleven coordinates simultaneously at all three letters. -/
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
/-- The three columns of an actual section share all eleven marginals. -/
structure Meet (p q x y z : Seat) : Prop where
  points : Rib p.n q.n x.n y.n z.n
  inside : Join p.x q.x x.x y.x z.x

def cap (p q x : Seat) := decide (x.n≤p.n+q.n) && bound p.x q.x x.x
def sums (p q x y : Seat) := decide (x.n+y.n≤p.n+2*q.n) && totalOK p.x q.x x.x y.x

def tail (p q x y : Seat) : Seat :=
  ⟨p.n+2*q.n-x.n-y.n,rest p.x q.x x.x y.x⟩

theorem Meet.total (h : Meet p q x y z) :
    bill x+bill y+bill z=bill p+2*bill q := by
  have u := h.points
  have v := h.inside.total
  unfold Rib at u; unfold bill; omega

theorem Meet.turn (h : Meet p q x y z) : Meet p q y z x := by
  obtain ⟨a,b⟩ := h
  refine ⟨?_,b.turn⟩
  unfold Rib at *; omega

theorem Meet.flip (h : Meet p q x y z) : Meet p q x z y := by
  obtain ⟨a,b⟩ := h
  constructor
  · unfold Rib at *; omega
  · unfold Join Rib at *; omega

theorem Meet.le (h : Meet p q x y z) : cap p q x=true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.points.2.1,h.inside.le⟩

theorem Meet.pair (h : Meet p q x y z) : sums p q x y=true := by
  have u := h.points; unfold Rib at u
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),h.inside.pair⟩

theorem Meet.recover (h : Meet p q x y z) : tail p q x y=z := by
  rw [tail,Albatross.recover_one h.points,h.inside.recover]

def shortlist (p q : Seat) := bank.filter (cap p q)

def compatible (p q x y : Seat) :=
  sums p q x y && cap p q (tail p q x y) && legal (tail p q x y)

def test (p q : Seat) :=
  let xs := shortlist p q
  xs.any fun x => xs.any (compatible p q x)

def gate (p q : Seat) :=
  let m := bill p+2*bill q
  decide (138≤m) &&
   (decide (162≤m) ||
    if 154≤m then !(shortlist p q).isEmpty else test p q)

theorem Meet.best (h : Meet p q x y z) (a : Real x) (r : bill x=46) :
    x∈shortlist p q := List.mem_filter.mpr ⟨a.tight r,h.le⟩

theorem Meet.first (h : Meet p q x y z) (a : Real x) (b : Real y)
    (c : Real z) (u : bill x=46) (v : bill y=46) : test p q=true := by
  apply List.any_eq_true.mpr
  refine ⟨x,h.best a u,List.any_eq_true.mpr ⟨y,h.turn.best b v,?_⟩⟩
  simp only [compatible,h.pair,h.recover,h.turn.turn.le,c.good,Bool.and_self]

theorem Meet.open_gate (h : Meet p q x y z) (a : Real x) (b : Real y)
    (c : Real z) : gate p q=true := by
  obtain ⟨u,e⟩ := a.start
  obtain ⟨v,f⟩ := b.start
  obtain ⟨w,g⟩ := c.start
  have := h.total
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),Bool.or_eq_true_iff.mpr ?_⟩
  by_cases k : 162≤bill p+2*bill q
  · exact .inl (decide_eq_true k)
  right
  by_cases r : 154≤bill p+2*bill q
  · rw [ite_eq_left r]
    have mem : ∃ t, t∈shortlist p q := by
      by_cases m : bill x=46
      · exact ⟨x,h.best a m⟩
      by_cases n : bill y=46
      · exact ⟨y,h.turn.best b n⟩
      exact ⟨z,h.turn.turn.best c (by omega)⟩
    obtain ⟨t,j⟩ := mem
    cases l : shortlist p q with
    | nil => rw [l] at j; contradiction
    | cons => rfl
  rw [ite_eq_right r]
  by_cases m : bill x=46
  · by_cases n : bill y=46
    · exact h.first a b c m n
    exact h.turn.turn.first c a b (by omega) m
  exact h.turn.first b c a (by omega) (by omega)

end Ternary.Canary
