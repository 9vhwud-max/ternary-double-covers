import Ternary.SpruceLeaf

/-! Conserve all six transverse pairs across a slicing direction. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


def Rib (p t a b c : Nat) : Prop :=
  a+b+c=p+2*t ∧ a≤p+t ∧ b≤p+t ∧ c≤p+t

def Mix (p t a b c : Six) : Prop :=
  Rib p.p t.p a.p b.p c.p ∧
  Rib p.q t.q a.q b.q c.q ∧
  Rib p.r t.r a.r b.r c.r ∧
  Rib p.s t.s a.s b.s c.s ∧
  Rib p.t t.t a.t b.t c.t ∧
  Rib p.u t.u a.u b.u c.u

variable {p t a b c : Six}

theorem Mix.total (h : Mix p t a b c) :
    wt a+wt b+wt c=wt p+2*wt t := by
  unfold Mix Rib at h
  unfold wt
  omega

theorem Mix.swap (h : Mix p t a b c) : Mix p t a c b := by
  unfold Mix Rib at *
  omega

theorem Mix.turn (h : Mix p t a b c) : Mix p t b c a := by
  unfold Mix Rib at *
  omega

def ps : Six := ⟨4,0,0,0,0,4⟩
def pn : Six := ⟨0,0,0,0,0,4⟩

def fromSide (v : Six) := hits v ⟨0,0,0,3,4,0⟩ || hits v ⟨0,3,0,0,4,0⟩
def toSide (v : Six) := fromSide v || hits v ⟨0,4,0,0,4,0⟩
def fromHub (v : Six) := hits v ⟨0,0,0,0,4,3⟩
def toHub (v : Six) := hits v ⟨0,0,4,4,0,0⟩

def cplus : List Six := [
  ⟨0,0,4,4,0,1⟩, ⟨0,0,4,5,0,0⟩, ⟨0,0,5,4,0,0⟩, ⟨0,4,0,0,4,1⟩,
  ⟨0,4,0,0,5,0⟩, ⟨0,5,0,0,4,0⟩, ⟨1,0,0,0,0,8⟩, ⟨1,0,4,4,0,0⟩,
  ⟨1,4,0,0,4,0⟩, ⟨2,0,0,0,0,7⟩, ⟨3,0,0,0,0,6⟩, ⟨4,0,0,0,0,5⟩,
  ⟨5,0,0,0,0,4⟩, ⟨6,0,0,0,0,3⟩, ⟨7,0,0,0,0,2⟩, ⟨8,0,0,0,0,1⟩]
def nplus : List Six := [
  ⟨0,0,0,0,3,5⟩, ⟨0,0,0,0,4,4⟩, ⟨0,0,0,0,5,3⟩, ⟨0,0,0,0,6,2⟩,
  ⟨0,0,0,0,7,1⟩, ⟨0,0,0,0,8,0⟩, ⟨0,0,0,3,0,5⟩, ⟨0,0,0,3,3,2⟩,
  ⟨0,0,0,3,4,1⟩, ⟨0,0,0,3,5,0⟩, ⟨0,0,0,4,0,4⟩, ⟨0,0,0,4,3,1⟩,
  ⟨0,0,0,4,4,0⟩, ⟨0,0,0,5,0,3⟩, ⟨0,0,0,5,3,0⟩, ⟨0,0,0,6,0,2⟩,
  ⟨0,0,0,7,0,1⟩, ⟨0,0,0,8,0,0⟩, ⟨0,0,3,4,0,1⟩, ⟨0,0,3,5,0,0⟩,
  ⟨0,0,4,4,0,0⟩, ⟨0,2,2,0,3,1⟩, ⟨0,2,2,0,4,0⟩, ⟨0,2,2,3,0,1⟩,
  ⟨0,2,2,4,0,0⟩, ⟨0,3,0,0,4,1⟩, ⟨0,3,0,0,5,0⟩, ⟨0,4,0,0,4,0⟩,
  ⟨3,0,0,0,0,5⟩, ⟨3,0,0,0,3,2⟩, ⟨3,0,0,0,4,1⟩, ⟨3,0,0,3,0,2⟩,
  ⟨3,0,0,4,0,1⟩, ⟨3,2,2,0,0,1⟩, ⟨4,0,0,0,0,4⟩, ⟨5,0,0,0,0,3⟩,
  ⟨6,0,0,0,0,2⟩]

/-- At the minimum and one above, record not just the possible column
but also the implications for the individual child entries. -/
def CRule (t a b c : Six) :=
  (seen t center || seen t cplus) &&
  (!toHub t || a.r == 0 || b.r == 0 || c.r == 0)

def NRule (t a b c : Six) :=
  (seen t regular || seen t nplus) &&
  (!(fromSide t || fromHub t) || (hits t b && hits t c)) &&
  (!toSide t || a.t == 0)

def rib (p t a b c : Nat) :=
  a+b+c == p+2*t && decide (a ≤ p+t) && decide (b ≤ p+t) && decide (c ≤ p+t)

def blend (p a b c : Six) : Six :=
  ⟨(a.p+b.p+c.p-p.p)/2,
   (a.q+b.q+c.q-p.q)/2,
   (a.r+b.r+c.r-p.r)/2,
   (a.s+b.s+c.s-p.s)/2,
   (a.t+b.t+c.t-p.t)/2,
   (a.u+b.u+c.u-p.u)/2⟩

def allowedMix (p t a b c : Six) :=
  rib p.p t.p a.p b.p c.p &&
  rib p.q t.q a.q b.q c.q &&
  rib p.r t.r a.r b.r c.r &&
  rib p.s t.s a.s b.s c.s &&
  rib p.t t.t a.t b.t c.t &&
  rib p.u t.u a.u b.u c.u

theorem Mix.allowed (h : Mix p t a b c) : allowedMix p t a b c = true := by
  simp only [allowedMix,rib,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  unfold Mix Rib at h
  omega

theorem Mix.blend (h : Mix p t a b c) : Spruce.blend p a b c=t := by
  cases t
  simp only [Spruce.blend,Six.mk.injEq,Mix,Rib] at h ⊢
  omega

def base (p : Six) (u v : List Six) (predicate : Six → Six → Six → Six → Bool) :=
  u.all fun a => v.all fun b => v.all fun c =>
    let t := blend p a b c
    !allowedMix p t a b c || predicate t a b c

theorem base_use {u v : List Six} {g : Six → Six → Six → Six → Bool}
    (run : base p u v g = true) (h : Mix p t a b c)
    (a' : a ∈ u) (b' : b ∈ v) (c' : c ∈ v) : g t a b c = true := by
  simp only [base,List.all_eq_true] at run
  have e := run a a' b b' c c'
  rw [h.blend,h.allowed] at e
  simpa using e

theorem baseC : base ps center center CRule = true := by decide +kernel
theorem baseN : base pn fixedSide regular NRule = true := by decide +kernel

end Ternary.Spruce
