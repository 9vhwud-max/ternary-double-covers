import Ternary.GallinuleHoles

namespace Ternary.Gallinule
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo

/-! Parity of both transverse line sums propagates a single heavy point to a rectangle. -/

section
def mirror (p : Map2) : Map2 := fun a b => p b a

variable {p : Map2} {a b s t : Ink}

theorem mirror_area (p : Map2) : area (mirror p)=area p := (area_v p).symm

theorem mirror_frame (h : Frame p) : Frame (mirror p) := by
  have e : mass2 (mirror p)=mass2 p := by rw [mass2,mirror_area]; rfl
  refine ⟨fun a b => h.ver b a,fun a b => h.hor b a,fun a => ?_,fun b => ?_,?_,?_⟩
  · rw [e]; exact h.col a
  · rw [e]; exact h.row b
  · rw [e,mirror_area,h.even]
  intro a b
  have := h.valid b a
  rw [miss] at this
  rw [miss,e]
  change mass2 p + 2*p b a - (vert p a+horiz p b) + vert p a + horiz p b =
    mass2 p + 2*p b a
  omega

theorem mirror_corner (c : Corner p x y) : Corner (mirror p) y x :=
  ⟨c.zero,c.col,c.row⟩

theorem mirror_cross (p : Map2) : area (cross (mirror p))=area (cross p) := by
  have e : cross (mirror p)=mirror (cross p) := by
    funext a b
    change (if vert p a=3 ∧ horiz p b=3 then 1 else 0)=
      (if horiz p b=3 ∧ vert p a=3 then 1 else 0)
    (repeat split) <;> first | rfl | grind
  rw [e,mirror_area]

theorem spread (h : Frame p) (c : Corner p x y) (z : area (reserve p)=0)
    (e : 2≤p a b) (sa : s≠a) (sx : s≠x) : 2≤p s b := by
  have by' : b≠y := by
    intro q; subst b
    have := c.sums; have := h.ver a y; omega
  have ax : a≠x := by
    intro q; subst a
    have := c.sums; have := h.hor x b; omega
  have v : vert p b=p x b+p a b+p s b := shuffled (fun i => p i b) ax sx (Ne.symm sa)
  have odd : vert p b%2≠0 := fun even => by have := reserve_at _ e even; omega
  have := c.row _ by'; have := h.ver a b
  omega

theorem heavy_square (h : Frame p) (c : Corner p x y) (z : area (reserve p)=0)
    (w : area (reserve (mirror p))=0) (e : 2≤p a b) : 4≤loads p := by
  obtain ⟨s,sa,sx⟩ := last_ink (a:=a) (b:=x) (by
    intro q; subst a
    have := c.sums; have := h.hor x b; omega)
  obtain ⟨t,tb,ty⟩ := last_ink (a:=b) (b:=y) (by
    intro q; subst b
    have := c.sums; have := h.ver a y; omega)
  have f := spread h c z e sa sx
  have m (i : Ink) (hi : 2≤p i b) : 2≤p i t :=
    spread (mirror_frame h) (mirror_corner c) w (a:=b) (b:=i) hi tb ty
  let q : Map2 := fun i j => big (p i j)
  have bound (i : Ink) (hi : 2≤p i b) : 2≤horiz q i := by
    have ht := sum3_two (q i) tb
    change big (p i t)+big (p i b)≤horiz q i at ht
    rw [big_eq (m _ hi),big_eq hi] at ht
    exact ht
  have := bound a e; have := bound s f
  have ht : horiz q s+horiz q a≤loads p := sum3_two (horiz q) sa
  omega

theorem no_cross (h : Frame p) (m : 5≤mass2 p) (c : Corner p x y) :
    area (cross p)=0 := by
  by_cases he : 0<area (cross p)
  · obtain ⟨a,b,ha⟩ := sample2 he
    have hc : horiz p a=3 ∧ vert p b=3 := by
      unfold cross at ha; split at ha <;> first | assumption | omega
    have := c.sums
    have ne : y≠b := by intro q; subst b; omega
    have := deficit_column h m hc.1 hc.2 ne (by omega)
    omega
  omega
end

/-! One price for both kinds of planar configurations. -/

section
variable {p : Map2}

theorem debit_paid (h : Frame p) (m : 5≤mass2 p) :
    area (cross p)≤2*(area (reserve p)+area (reserve (mirror p))) := by
  have a := debit_cross h m
  have mm : mass2 (mirror p)=mass2 p := by rw [mass2,mirror_area]; rfl
  have b := debit_cross (mirror_frame h) (by omega)
  rw [mirror_cross] at b
  omega

theorem hollow_paid (h : Frame p) (m : 5≤mass2 p) (c : Corner p x y) :
    4*area (hollow p) ≤ 4*(area (reserve p)+area (reserve (mirror p)))+loads p := by
  have tiny : area (hollow p)≤1 := by
    by_cases he : 2≤area (hollow p)
    · have := two_holes h he; omega
    omega
  by_cases e : 0<area (reserve p)+area (reserve (mirror p))
  · omega
  have hh : ∃ a b, 2≤p a b := by
    by_cases ex : ∃ a b, 2≤p a b
    · exact ex
    have := (h.light (fun a b => Nat.le_of_not_lt (fun q => ex ⟨a,b,q⟩))).cap
    have := h.even; omega
  obtain ⟨a,b,hab⟩ := hh
  have := heavy_square h c (by omega) (by omega) hab
  omega

theorem small_paid (h : Frame p) (m : mass2 p≤4) :
    4*area (hollow p)≤area (cross p)+4*(area (reserve p)+area (reserve (mirror p))) := by
  by_cases e : 0<area (hollow p)
  · obtain ⟨x,y,hx⟩ := sample2 e
    have c := is_corner h hx
    have := Corner.defect h c
    have m4 : mass2 p=4 := by omega
    have cap : area (hollow p)≤2 := by
      by_cases he : 2≤area (hollow p)
      · exact (two_holes h he).1
      omega
    by_cases ex : ∃ a b, 2≤p a b
    · obtain ⟨a,b,hab⟩ := ex
      have hf := h.four m4 _ _ hab
      have := reserve_at p hab (by omega)
      have := reserve_at (mirror p) (a:=b) (b:=a) hab
        (show horiz p a%2=0 by omega)
      omega
    have tiny : area (hollow p)≤1 := by
      by_cases he : 2≤area (hollow p)
      · exact False.elim (ex (two_holes h he).2.2)
      omega
    have := four_cross (h.light (fun a b => Nat.le_of_not_lt (fun q => ex ⟨a,b,q⟩))) c m4
    omega
  omega

/-- Joint estimate for crossings and holes. The coefficient of the heavy
point term is one, even when the number of words is unbounded. -/
theorem planar (h : Frame p) (r : Nat) (hr : 2≤r) :
    4*area (hollow p)+(r+1)*area (debit p) ≤ area (cross p)+
      2*r*(area (reserve p)+area (reserve (mirror p)))+loads p := by
  have := h.even
  have rate := Nat.mul_le_mul_right (area (reserve p)+area (reserve (mirror p)))
    (show 4≤2*r by omega)
  by_cases m : 5≤mass2 p
  · have de : debit p=cross p := funext (fun _ => funext fun _ => ite_eq_left (by omega))
    rw [de,Nat.add_mul,Nat.one_mul]
    by_cases e : 0<area (hollow p)
    · obtain ⟨x,y,hx⟩ := sample2 e
      have c := is_corner h hx
      have := hollow_paid h m c
      rw [no_cross h m c,Nat.mul_zero]
      omega
    have u := Nat.mul_le_mul_left r (debit_paid h m)
    rw [←Nat.mul_assoc,Nat.mul_comm r 2] at u
    omega
  have de : debit p=(fun _ _ => 0) := funext (fun _ => funext fun _ => ite_eq_right (by omega))
  have := small_paid h (by omega)
  rw [de,area_const,Nat.mul_zero]
  omega
end

end Ternary.Gallinule
