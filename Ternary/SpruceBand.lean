import Ternary.SpruceMix

/-! If there are just two cheap children, use intervals rather than classifying the third child. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {p t a b c : Six}

def rangeOne (p a b : Nat) (f : Nat → Bool) :=
  let r := max a b - p
  upto (fun k => f (r+k)) (a+b-r)

private theorem inside {p t a b c : Nat} (h : Rib p t a b c) {f : Nat → Bool}
    (ok : rangeOne p a b f = true) : f t = true := by
  unfold Rib at h
  unfold rangeOne at ok
  have r := upto_use (v:=t-(max a b-p)) ok (by omega)
  rwa [show max a b-p+(t-(max a b-p))=t by omega] at r

def between (p a b : Six) (f : Six → Bool) :=
  rangeOne p.p a.p b.p fun p' =>
  rangeOne p.q a.q b.q fun q' =>
  rangeOne p.r a.r b.r fun r' =>
  rangeOne p.s a.s b.s fun s' =>
  rangeOne p.t a.t b.t fun t' =>
  rangeOne p.u a.u b.u fun u' =>
  f ⟨p',q',r',s',t',u'⟩

private theorem enclose (h : Mix p t a b c) {f : Six → Bool}
    (ok : between p a b f = true) : f t = true := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  unfold between at ok
  exact inside h6 (inside h5 (inside h4 (inside h3 (inside h2 (inside h1 ok)))))

def interval (p : Six) (m : Nat) (u v : List Six) (f : Six → Six → Six → Bool) :=
  u.all fun a => v.all fun b =>
    between p a b fun t => wt t != m || f t a b

theorem interval_use {m : Nat} {u v : List Six} {f : Six → Six → Six → Bool}
    (run : interval p m u v f = true) (h : Mix p t a b c)
    (eq : wt t = m) (ha : a ∈ u) (hb : b ∈ v) : f t a b = true := by
  simp only [interval,List.all_eq_true] at run
  have j := enclose h (run a ha b hb)
  simpa [eq] using j

def goodC (t _a _b : Six) := seen t cplus && !toHub t

def goodA (t a _b : Six) := seen t nplus && !(fromSide t || fromHub t) &&
  (!toSide t || a.t == 0)

def goodB (t b c : Six) := seen t nplus && !(fromSide t || fromHub t) &&
  (!toSide t || b.t+c.t == pn.t+2*t.t)

set_option maxHeartbeats 20000000
theorem bandC : interval ps 9 center center goodC = true := by decide +kernel
theorem bandA : interval pn 8 fixedSide regular goodA = true := by decide +kernel
theorem bandB : interval pn 8 regular regular goodB = true := by decide +kernel

end Ternary.Spruce
