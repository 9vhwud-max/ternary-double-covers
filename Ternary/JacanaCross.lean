import Ternary.HornbillBill

namespace Ternary.Jacana
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule
open Hornbill

/-! A single transverse price for both kinds of swollen crossing. -/

section
variable {p : Map2} {a b t : Ink}

/-- Transverse charge at a heavy point. -/
def tariff (s t : Nat) := s+t+2*(s*t)
def deposit (p : Map2) : Map2 := fun a b =>
  big (p a b)*tariff (idle (vert p b)) (idle (horiz p a))
def extraDebit (p : Map2) : Map2 := fun a b =>
  if 10<area p then Gallinule.debit p a b else 0

theorem split_charge (p : Map2) :
    area (reserve p)+area (reserve (mirror p))≤area (deposit p) := by
  rw [←mirror_area (reserve (mirror p)),←area_add]
  apply grid_le
  intro a b
  change big (p a b)*idle (vert p b)+big (p a b)*idle (horiz p a)≤_
  rw [←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem charge_four (p : Map2) (e : 2≤p a b)
    (r : horiz p a%2=0) (c : vert p b%2=0) : 4≤area (deposit p) := by
  have g := grid_one (deposit p) a b
  rw [deposit,big_eq e,idle,idle,c,r] at g
  exact g

/-- On a page of mass at least six a crossing fixes its row and column. -/
theorem only_row (h : Frame p) (m : 6≤mass2 p) (r : horiz p x=3)
    (c : vert p y=3) (s : horiz p a=3) : a=x := by
  by_cases ne : a=x
  · exact ne
  obtain ⟨t,ta,tx⟩ := last_ink ne
  have b (u : Ink) : p t u≤2 := by
    have e : vert p u=p x u+p a u+p t u :=
      shuffled (fun v => p v u) ne tx (Ne.symm ta)
    have := exact_row h r u; have := exact_row h s u; have := h.ver t u
    omega
  have q : area p=horiz p x+horiz p a+horiz p t := shuffled _ ne tx (Ne.symm ta)
  have w : horiz p t≤p t y+2*2 := upper3 _ b y
  have := h.even; have := exact_col h c t; omega

theorem mass_mirror (p : Map2) : mass2 (mirror p)=mass2 p := by
  rw [mass2,mirror_area]; rfl

theorem at_most_one (h : Frame p) (m : 6≤mass2 p)
    (r : horiz p x=3) (c : vert p y=3) : area (Gallinule.cross p)≤1 := by
  have mm : 6≤mass2 (mirror p) := by rw [mass_mirror]; exact m
  have f (a b : Ink) : Gallinule.cross p a b=(if a=x ∧ b=y then 1 else 0) := by
    unfold Gallinule.cross
    have q (e : horiz p a=3 ∧ vert p b=3) : a=x ∧ b=y :=
      ⟨only_row h m r c e.1,
        only_row (mirror_frame h) mm (x:=y) (y:=x) (a:=b) c r e.2⟩
    split <;> split <;> first | rfl | grind
  obtain ⟨u,v,ux,vx,uv⟩ := other_two x
  obtain ⟨a,b,ay,by',ab⟩ := other_two y
  unfold area
  rw [shuffled _ ux vx uv]
  unfold horiz
  rw [shuffled (Gallinule.cross p x) ay by' ab,shuffled (Gallinule.cross p u) ay by' ab,
    shuffled (Gallinule.cross p v) ay by' ab]
  simp [f,ux,vx,ay,by']

theorem five_even (h : Frame p) (m : mass2 p=5) (r : horiz p x=3)
    (c : vert p y=3) (e : 2≤p a b) : vert p b%2=0 := by
  have := h.ver a b; have := h.col b
  have n : b≠y := by intro l; subst b; omega
  obtain ⟨u,ub,uy⟩ := last_ink n
  have eq : area p=vert p y+vert p b+vert p u := by
    rw [area_v,shuffled _ n uy (Ne.symm ub)]
  have := h.even
  by_cases d : vert p b%2=0
  · exact d
  have := deficit_column h (by omega) r c uy (by omega)
  omega

theorem five_paid (h : Frame p) (m : mass2 p=5)
    (r : horiz p x=3) (c : vert p y=3) : area (Gallinule.cross p)≤area (deposit p) := by
  by_cases e : ∃ a b, 2≤p a b
  · obtain ⟨a,b,g⟩ := e
    have s := five_even h m r c g
    have q := five_even (mirror_frame h) ((mass_mirror p).trans m)
      (x:=y) (y:=x) (a:=b) (b:=a) c r g
    exact Nat.le_trans (cross_cap h g) (charge_four _ g q s)
  have w := grid_le (p:=p) (q:=fun _ _ => 1) (fun a b =>
    Nat.le_of_not_gt (fun t => e ⟨a,b,t⟩))
  rw [area_const,h.even,m] at w
  omega

theorem total_charge (h : Frame p) :
    area (Gallinule.debit p)+area (extraDebit p)≤area (deposit p) := by
  have := h.even
  by_cases q : 8<area p
  · have b : Gallinule.debit p=Gallinule.cross p := by funext a b; simp [Gallinule.debit,q]
    by_cases z : 0<area (Gallinule.cross p)
    · obtain ⟨x,y,hxy⟩ := sample2 z
      have r : horiz p x=3 ∧ vert p y=3 := by
        unfold Gallinule.cross at hxy; split at hxy <;> first | assumption | omega
      by_cases e : 10<area p
      · have a : extraDebit p=Gallinule.debit p := by funext i j; simp [extraDebit,e]
        have f := at_most_one h (by omega) r.1 r.2
        have g := debit_cross h (by omega)
        have t := debit_cross (mirror_frame h) (by rw [mass_mirror]; omega)
        rw [mirror_cross] at t
        rw [a,b]
        have := split_charge p
        omega
      have a : area (extraDebit p)=0 := by
        have f : extraDebit p=(fun _ _ => 0) := by funext a b; simp [extraDebit,e]
        rw [f,area_const]
      rw [a,b,Nat.add_zero]
      exact five_paid h (by omega) r.1 r.2
    have g : extraDebit p=Gallinule.cross p ∨ area (extraDebit p)=0 := by
      by_cases e : 10<area p
      · left; funext a v; simp [extraDebit,e,b]
      right
      have f : extraDebit p=(fun _ _ => 0) := by funext a b; simp [extraDebit,e]
      rw [f,area_const]
    rw [b]
    rcases g with g|g
    · rw [g]; omega
    omega
  have f : Gallinule.debit p=(fun _ _ => 0) := by funext a b; simp [Gallinule.debit,q]
  have g : extraDebit p=(fun _ _ => 0) := by funext a b; simp [extraDebit,f]
  simp [f,g,area_const]
end

end Ternary.Jacana
