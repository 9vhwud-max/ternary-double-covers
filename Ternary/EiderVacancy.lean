import Ternary.DotterelTail

namespace Ternary.Eider
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}

/-! Uncapped ternary planes and the two-direction area calculus. -/

section
/-- The equations of an all-pair section, without any lightness hypothesis. -/
structure Frame (p : Map2) : Prop where
  hor : ∀ a b, 2*p a b ≤ horiz p a
  ver : ∀ a b, 2*p a b ≤ vert p b
  row : ∀ a, horiz p a ≤ mass2 p
  col : ∀ b, vert p b ≤ mass2 p
  even : area p = 2*mass2 p
  valid : ∀ a b, miss p a b + horiz p a + vert p b = mass2 p + 2*p a b

theorem frame_of_words {α : Type} {l : List α} {p : Map2} {w : α → Nat} {u r : α → Ink}
    (hp : ∀ a b, 2*p a b=pairs2 l w u r a b) : Frame p := by
  have em := recover hp
  have en : mass2 p=total l w := by unfold mass2; omega
  refine ⟨?_,?_,?_,?_,by omega,?_⟩
  · intro a b; rw [hp,horizontals hp]; exact pairs2_le l w u r a b
  · intro a b; rw [hp,verticals hp,pairs2_comm]; exact pairs2_le l w r u b a
  · intro a; rw [horizontals hp,en]; exact shade_le l w u a
  · intro b; rw [verticals hp,en]; exact shade_le l w r b
  intro a b
  rw [miss_count hp,horizontals hp,verticals hp,hp,overlap2,en]

variable {p : Map2}

theorem Frame.light (h : Frame p) (e : ∀ a b, p a b≤1) : Plane p :=
  ⟨e,h.hor,h.ver,h.even,h.valid⟩

theorem Frame.bound (h : Frame p) (a b : Ink) : 2*p a b ≤ mass2 p :=
  Nat.le_trans (h.hor a b) (h.row a)

theorem Frame.four (h : Frame p) (e : mass2 p=4) (a b : Ink) (t : 2≤p a b) :
    p a b=2 ∧ horiz p a=4 ∧ vert p b=4 := by
  have := h.hor a b; have := h.ver a b; have := h.row a; have := h.col b
  omega

theorem ternary_le {f g : Ink → Nat} (h : ∀ a, f a ≤ g a) : sum3 f ≤ sum3 g := by
  have := h 0; have := h 1; have := h 2; unfold sum3; omega

theorem grid_le {p q : Map2} (h : ∀ a b, p a b ≤ q a b) : area p ≤ area q :=
  ternary_le fun a => ternary_le (h a)

theorem grid_one (p : Map2) (a b : Ink) : p a b ≤ area p :=
  Nat.le_trans (one3 (p a) b) (one3 (horiz p) a)

theorem grid_pair (p : Map2) {a b c t : Ink} (h : a≠c ∨ b≠t) :
    p a b + p c t ≤ area p := by
  by_cases e : a=c
  · subst c
    have q := h.resolve_left (fun n => n rfl)
    obtain ⟨z,hz,ht⟩ := last_ink q
    apply Nat.le_trans _ (one3 (horiz p) a)
    rw [horiz,shuffled _ (Ne.symm q) hz (Ne.symm ht)]
    omega
  obtain ⟨z,hz,ht⟩ := last_ink e
  have q : p a b ≤ horiz p a := one3 _ _
  have r : p c t ≤ horiz p c := one3 _ _
  rw [area,shuffled _ (Ne.symm e) hz (Ne.symm ht)]
  omega
end

/-! The heavy cost of a vacancy and of simultaneous partial rows. -/

section
def big (n : Nat) := if 2≤n then 1 else 0

def loads (p : Map2) := area (fun a b => big (p a b))

theorem big_eq {n : Nat} (h : 2≤n) : big n=1 := by simp [big,h]

theorem area_add (p q : Map2) :
    area (fun a b => p a b + q a b) = area p + area q := by
  simp only [area,horiz,sum3]; omega

theorem area_scale (n : Nat) (p : Map2) :
    area (fun a b => n * p a b) = n * area p := by
  simp only [area,horiz,sum3,Nat.mul_add]

theorem area_const (n : Nat) : area (fun _ _ => n) = 9*n := by
  simp only [area,horiz,sum3]; omega

variable {p : Map2}

/-- A fifth word in a plane with a vacant point forces at least two heavy points. -/
theorem Frame.extra (h : Frame p) (e : 5≤mass2 p) (z : p x y=0) :
    2≤loads p := by
  have main : area (fun a b => 2*p a b + 2*(pinAt x a*pinAt y b)) ≤
      area (fun a b => 2+(mass2 p-2)*big (p a b)) := by
    apply grid_le
    intro a b
    have := h.bound a b
    by_cases ha : x=a
    · subst a
      by_cases hb : y=b
      · subst b; simp [pinAt,z,big]
      simp only [pinAt,ite_true,ite_eq_right hb,Nat.mul_zero,Nat.add_zero]
      unfold big; split <;> simp <;> omega
    simp only [pinAt,ite_eq_right ha,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    unfold big; split <;> simp <;> omega
  have unit : area (fun a b => pinAt x a*pinAt y b)=1 := by
    exact (show ∀ a b : Ink, area (fun i j => pinAt a i*pinAt b j)=1 by decide) x y
  rw [area_add,area_scale,area_scale,unit,area_add,area_const,area_scale,h.even] at main
  by_cases q : 2≤loads p
  · exact q
  have hu := Nat.mul_le_mul_left (mass2 p-2) (show loads p≤1 by omega)
  unfold loads at hu
  omega

/-- Two different transverse partial lines through a vacancy. -/
structure Corner (p : Map2) (a b : Ink) : Prop where
  zero : p a b=0
  row : ∀ t, t≠b → p a t=1
  col : ∀ t, t≠a → p t b=1

theorem Corner.sums (c : Corner p x y) : horiz p x=2 ∧ vert p y=2 := by
  obtain ⟨a,b,ha,hb,hab⟩ := other_two x
  obtain ⟨s,t,hs,ht,hst⟩ := other_two y
  unfold horiz vert
  rw [shuffled (p x) hs ht hst,shuffled (fun i => p i y) ha hb hab,c.zero,c.row _ hs,
    c.row _ ht,c.col _ ha,c.col _ hb]
  decide

theorem Corner.defect (h : Frame p) (e : Corner p x y) :
    miss p x y+4=mass2 p := by
  have := h.valid x y; have := e.sums; have := e.zero; omega

theorem Corner.rows {a b : Ink} (c : Corner p x y) (f : Corner p a b)
    (ne : x≠a ∨ y≠b) : x≠a ∧ y≠b := by
  constructor
  · intro e; subst a
    have := c.row b (Ne.symm (ne.resolve_left (fun q => q rfl)))
    have := f.zero; omega
  intro e; subst b
  have := c.col a (Ne.symm (ne.resolve_right (fun q => q rfl)))
  have := f.zero; omega

theorem Corner.third {a b s t : Ink} (h : Frame p) (c : Corner p x y)
    (f : Corner p a b) (sa : s≠a) (sx : s≠x) (tb : t≠b) (ty : t≠y)
    (xa : x≠a) (yb : y≠b) :
    p s t=2 ∧ horiz p s=4 ∧ vert p t=4 := by
  have ht : area p=horiz p x+horiz p a+horiz p s :=
    shuffled _ (Ne.symm xa) sx (Ne.symm sa)
  have hr : horiz p s=p s y+p s b+p s t :=
    shuffled _ (Ne.symm yb) ty (Ne.symm tb)
  have := c.sums; have := f.sums; have := c.col _ sx; have := f.col _ sa
  have := h.row s; have := h.even; have := Corner.defect h c
  exact h.four (by omega) _ _ (by omega)
end

end Ternary.Eider
