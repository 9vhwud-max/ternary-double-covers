import Ternary.FlamingoCubic

namespace Ternary.Gallinule
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo

/-! Crossings in a plane of mass at least five require a heavy point on an even line. -/

section
/-- Point scores on an array of half-multiplicities. -/
def cross (p : Map2) : Map2 := fun a b =>
  if horiz p a=3 ∧ vert p b=3 then 1 else 0

def hollow (p : Map2) : Map2 := fun a b =>
  if p a b=0 ∧ horiz p a=2 ∧ vert p b=2 then 1 else 0

def reserve (p : Map2) : Map2 := fun a b => big (p a b) * idle (vert p b)

def debit (p : Map2) : Map2 := fun a b =>
  if 8<area p then cross p a b else 0

theorem sample3 {f : Ink → Nat} (h : 0<sum3 f) : ∃ a, 0<f a := by
  unfold sum3 at h
  by_cases a : 0<f 0
  · exact ⟨_,a⟩
  by_cases b : 0<f 1
  · exact ⟨_,b⟩
  exact ⟨2,by omega⟩

variable {p : Map2} {a b : Ink}

theorem sample2 (e : 0<area p) : ∃ x y, 0<p x y := by
  obtain ⟨x,hx⟩ := sample3 (f:=horiz p) e
  obtain ⟨y,hy⟩ := sample3 (f:=p x) hx
  exact ⟨x,y,hy⟩

theorem cross_cap (h : Frame p) (e : 2≤p x y) : area (cross p)≤4 := by
  have r := h.hor x y; have s := h.ver x y
  have row : horiz (cross p) x=0 := by
    have ht (b : Ink) : cross p x b=0 := by simp [cross,show horiz p x≠3 by omega]
    simp [horiz,sum3,ht]
  have bound (a : Ink) : horiz (cross p) a≤2 := by
    have hb (b : Ink) : cross p a b≤1 := by unfold cross; split <;> decide
    have hx : cross p a y=0 := by simp [cross,show vert p y≠3 by omega]
    have hy : horiz (cross p) a≤cross p a y + 2*1 := upper3 _ hb y
    omega
  have hy : area (cross p)≤horiz (cross p) x + 2*2 := upper3 _ bound x
  omega

theorem reserve_at (p : Map2) {a b : Ink} (hp : 2≤p a b) (hv : vert p b%2=0) :
    1≤area (reserve p) := by
  have q := grid_one (reserve p) a b
  rw [reserve,big_eq hp,idle,hv] at q
  exact q

theorem deficit_column (h : Frame p) (m : 5≤mass2 p)
    (r : horiz p x=3) (c : vert p y=3) (ne : a≠y) (t : vert p a%2=0) :
    4≤vert p a := by
  have hx := exact_row h r a
  have mn := h.ver x a
  by_cases q : 4≤vert p a
  · exact q
  have eq : vert p a=2 := by omega
  obtain ⟨b,ba,by'⟩ := last_ink ne
  have areaEq : area p=vert p y+vert p a+vert p b := by
    rw [area_v,shuffled _ ne by' (Ne.symm ba)]
  have := h.col b; have := h.even
  have m5 : mass2 p=5 := by omega
  have bound (w : Ink) : horiz p w≤4 := by
    have p1 := exact_col h c w
    have p2 := h.ver w a
    have p3 := h.bound w b
    rw [horiz,shuffled _ ne by' (Ne.symm ba)]
    omega
  obtain ⟨u,z,ux,zx,uz⟩ := other_two x
  have col : vert p a=p x a+p u a+p z a :=
    shuffled (fun w => p w a) ux zx uz
  have short (w : Ink) (hw : p w a=0) : horiz p w=2 := by
    have p1 := exact_col h c w
    have p2 := h.hor w b
    have p3 := h.hor w y
    rw [horiz,shuffled _ ne by' (Ne.symm ba)] at p2 p3 ⊢
    omega
  have areaRow : area p=horiz p x+horiz p u+horiz p z := shuffled _ ux zx uz
  rcases (show p u a=0 ∨ p z a=0 by omega) with hu|hz
  · have := short u hu; have := bound z; omega
  have := short z hz; have := bound u; omega

theorem debit_cross (h : Frame p) (m : 5≤mass2 p) :
    area (cross p) ≤ 4*area (reserve p) := by
  by_cases he : 0<area (cross p)
  · obtain ⟨a,b,ha⟩ := sample2 he
    have hc : horiz p a=3 ∧ vert p b=3 := by unfold cross at ha; split at ha <;> first | assumption | omega
    obtain ⟨u,w,ub,wb,uw⟩ := other_two b
    have eq : area p=vert p b+vert p u+vert p w := by
      rw [area_v,shuffled _ ub wb uw]
    have := h.even
    obtain ⟨z,bz,hz⟩ : ∃ z, z≠b ∧ vert p z%2=0 := by
      rcases (show vert p u%2=0 ∨ vert p w%2=0 by omega) with xu|xw
      · exact ⟨_,ub,xu⟩
      exact ⟨_,wb,xw⟩
    have hu := deficit_column h m hc.1 hc.2 bz hz
    by_cases ex : ∃ t, 2≤p t z
    · obtain ⟨t,ht⟩ := ex
      have := reserve_at _ ht hz; have := cross_cap h ht; omega
    have d : vert p z≤3*1 := bounded3 _ (fun a =>
      Nat.le_of_not_lt (fun e => ex ⟨a,e⟩))
    omega
  omega
end

/-! Simultaneous partial directions: one hole or two. -/

section
variable {p : Map2} {a b : Ink}

theorem short_bits (f : Ink → Nat) (h : ∀ a, 2*f a≤sum3 f)
    (e : sum3 f=2) (q : f x=0) (ne : a≠x) : f a=1 := by
  obtain ⟨b,bx,ba⟩ := last_ink (Ne.symm ne)
  have := h a; have := h b; have := e
  rw [shuffled _ ne bx (Ne.symm ba)] at e
  omega

theorem is_corner (h : Frame p) (e : 0<hollow p x y) : Corner p x y := by
  have z : p x y=0 ∧ horiz p x=2 ∧ vert p y=2 := by
    unfold hollow at e
    split at e <;> first | assumption | omega
  exact ⟨z.1,fun _ n => short_bits _ (h.hor x) z.2.1 z.1 n,
    fun _ n => short_bits (fun i => p i y) (fun i => h.ver i y) z.2.2 z.1 n⟩

theorem row_one (h : Frame p) (x : Ink) : horiz (hollow p) x≤1 := by
  by_cases e : 0<horiz (hollow p) x
  · obtain ⟨y,hy⟩ := sample3 (f:=hollow p x) e
    have c := is_corner h hy
    obtain ⟨a,b,ha,hb,ab⟩ := other_two y
    have bound : hollow p x y≤1 := by unfold hollow; split <;> decide
    rw [horiz,shuffled _ ha hb ab]
    have ea : hollow p x a=0 := by simp [hollow,c.row _ ha]
    have eb : hollow p x b=0 := by simp [hollow,c.row _ hb]
    omega
  omega

theorem two_holes (h : Frame p) (e : 2≤area (hollow p)) :
    area (hollow p)≤2 ∧ mass2 p=4 ∧ ∃ s t, 2≤p s t := by
  obtain ⟨x,y,hx⟩ := sample2 (p:=hollow p) (by omega)
  have c := is_corner h hx
  obtain ⟨i,j,ix,jx,ij⟩ := other_two x
  have sum : area (hollow p)=horiz (hollow p) x+horiz (hollow p) i+horiz (hollow p) j :=
    shuffled _ ix jx ij
  obtain ⟨a,ax,ha⟩ : ∃ a, a≠x ∧ 0<horiz (hollow p) a := by
    have := row_one h x
    rcases (show 0<horiz (hollow p) i ∨ 0<horiz (hollow p) j by omega) with ei|ej
    · exact ⟨i,ix,ei⟩
    exact ⟨j,jx,ej⟩
  obtain ⟨b,hb⟩ := sample3 (f:=hollow p a) ha
  have f := is_corner h hb
  have yb := (c.rows f (Or.inl (Ne.symm ax))).2
  obtain ⟨s,sa,sx⟩ := last_ink ax
  obtain ⟨t,ty,tb⟩ := last_ink yb
  have ht := Corner.third h c f sa sx tb ty (Ne.symm ax) yb
  have hh : horiz (hollow p) s=0 := by
    have zero (i : Ink) : hollow p s i=0 := by simp [hollow,ht.2.1]
    simp [horiz,sum3,zero]
  have bnd : area (hollow p)≤horiz (hollow p) s+2*1 := upper3 _ (row_one h) s
  have totalEq : area p=horiz p x+horiz p a+horiz p s :=
    shuffled _ ax sx (Ne.symm sa)
  have := c.sums; have := f.sums; have := h.even
  exact ⟨by omega,by omega,s,t,by omega⟩

theorem four_cross (hp : Plane p) (c : Corner p x y) (m : mass2 p=4) :
    4≤area (cross p) := by
  obtain ⟨u,w,ux,wx,uw⟩ := other_two x
  obtain ⟨a,b,ay,by',ab⟩ := other_two y
  have e : area p=horiz p x+horiz p u+horiz p w := shuffled _ ux wx uw
  have f : area p=vert p y+vert p a+vert p b := by rw [area_v,shuffled _ ay by' ab]
  have := c.sums; have := hp.even
  have := hp.smallH u; have := hp.smallH w; have := hp.smallV a; have := hp.smallV b
  have two (i : Ink) (hi : horiz p i=3) : 2≤horiz (cross p) i := by
    have z : cross p i a+cross p i b≤horiz (cross p) i := sum3_two (cross p i) ab
    rw [show cross p i a=1 by simp [cross,hi,show vert p a=3 by omega],
      show cross p i b=1 by simp [cross,hi,show vert p b=3 by omega]] at z
    exact z
  have := two u (by omega); have := two w (by omega)
  have bound : horiz (cross p) u+horiz (cross p) w≤area (cross p) :=
    sum3_two (horiz (cross p)) uw
  omega
end

end Ternary.Gallinule
