import Ternary.Exclusion

/-! Full pair-support rigidity at the four-dimensional optimum. -/
namespace Ternary.Support

private theorem narrow {x : P3} (h : ok3 x) :
    11 ≤ size3 x ∧ (size3 x = 11 →
      x.1.1.1 = 0 ∧
      4*x.1.1.2 = 3*x.2.2.1 ∧
      4*x.1.2.1 = 3*x.2.1.2 ∧
      4*x.2.1.1 = 3*x.1.2.2) := by
  refine ⟨h.2.1, fun e => ?_⟩
  rcases (rigid x h).1 e with rfl|rfl|rfl <;> decide

private theorem widths {s t l m n x y z : Nat}
    (h : l+m+n+t = 33+s)
    (cap : bound 0 s x y z)
    (hl : 11 ≤ l) (hm : 11 ≤ m) (hn : 11 ≤ n)
    (hx : l=11 → x=0) (hy : m=11 → y=0) (hz : n=11 → z=0) :
    t ≤ s ∧ (s=3 → t≠2) ∧ (s=t → s=0 ∧ l=11 ∧ m=11 ∧ n=11) := by
  unfold bound at cap
  lia

private def axisRule (s t a b c d e f : Nat) : Prop :=
  t ≤ s ∧ (s=3 → t≠2) ∧
  (s=t → s=0 ∧ 2*a=3*d ∧ 2*b=3*e ∧ 2*c=3*f)

/-- In the order of the three surviving axes, a,b,c count singleton
supports and d,e,f the complementary supports in the original cover. -/
private theorem rule {s t a b c d e f : Nat}
    (hs : s+a+b+c=9) (ht : t+d+e+f=6)
    (hp : projection4 (((0,a),(b,0)),((c,0),(0,t)))
      (((s,0),(0,f)),((0,e),(d,6)))) : axisRule s t a b c d e f := by
  obtain ⟨x,y,z,hx,hy,hz,hp⟩ := hp
  obtain ⟨lx,rx⟩ := narrow hx
  obtain ⟨ly,ry⟩ := narrow hy
  obtain ⟨lz,rz⟩ := narrow hz
  clear hx hy hz
  simp only [flags3] at hp
  obtain ⟨hs₀,ha,hb,hf,hc,he,hd,hg⟩ := hp
  replace ha := ha.1
  replace hb := hb.1
  replace hc := hc.1
  replace hd := hd.1
  replace he := he.1
  replace hf := hf.1
  replace hg := hg.1
  have sum : size3 x + size3 y + size3 z + t = 33+s := by
    have := hs₀.1
    simp only [size3, c30, c31, c32, c33]
    lia
  obtain ⟨h₁,h₂,h₃⟩ := widths sum hs₀ lx ly lz
    (fun h => (rx h).1) (fun h => (ry h).1) (fun h => (rz h).1)
  refine ⟨h₁,h₂,fun h => ?_⟩
  obtain ⟨z₀,ex,ey,ez⟩ := h₃ h
  obtain ⟨_,ax,bx,cx⟩ := rx ex
  obtain ⟨_,ay,by',cy⟩ := ry ey
  obtain ⟨_,az,bz,cz⟩ := rz ez
  exact ⟨z₀, by lia, by lia, by lia⟩

private theorem single {a b c d e f g h : Nat}
    (hs : a+b+c+d=9) (ht : e+f+g+h=6)
    (p : axisRule a e b c d f g h)
    (q : axisRule b f a c d e g h)
    (r : axisRule c g a b d e f h)
    (u : axisRule d h a b c e f g) :
    (a=9 ∧ e=6) ∨ (b=9 ∧ f=6) ∨ (c=9 ∧ g=6) ∨ (d=9 ∧ h=6) := by
  have tie : a=e ∨ b=f ∨ c=g ∨ d=h := by
    have := p.1
    have := q.1
    have := r.1
    have := u.1
    lia
  have ratios : 2*a=3*e ∧ 2*b=3*f ∧ 2*c=3*g ∧ 2*d=3*h := by
    rcases tie with he|he|he|he
    · obtain ⟨z,x,y,w⟩ := p.2.2 he
      lia
    · obtain ⟨z,x,y,w⟩ := q.2.2 he
      lia
    · obtain ⟨z,x,y,w⟩ := r.2.2 he
      lia
    · obtain ⟨z,x,y,w⟩ := u.2.2 he
      lia
  have := p.2.1
  have := q.2.1
  have := r.2.1
  have := u.2.1
  lia

/-- All 9 one-pair boxes share one axis; all 6 three-pair boxes
use its complement. Six further boxes have four pair sides. -/
def concentrated (x : P4) : Prop :=
  x = ((((0,9),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((0,0),(6,6)))) ∨
  x = ((((0,0),(9,0)),((0,0),(0,0))),(((0,0),(0,0)),((0,6),(0,6)))) ∨
  x = ((((0,0),(0,0)),((9,0),(0,0))),(((0,0),(0,6)),((0,0),(0,6)))) ∨
  x = ((((0,0),(0,0)),((0,0),(0,6))),(((9,0),(0,0)),((0,0),(0,6))))

theorem optimal_support (x : P4) (hx : ok4 x) : concentrated x := by
  obtain ⟨z₀,hs,z₂,ht,z₄⟩ := optimal x hx
  obtain ⟨_,_,_,_,_,_,p,q,r,u⟩ := hx
  rcases x with ⟨⟨⟨⟨z,a⟩,b,i⟩,⟨c,j⟩,k,h⟩,⟨⟨d,l⟩,m,g⟩,⟨n,f⟩,e,w⟩
  simp only [c40,c41,c42,c43,c44] at z₀ hs z₂ ht z₄
  have zeros : i=0 ∧ j=0 ∧ k=0 ∧ l=0 ∧ m=0 ∧ n=0 := by lia
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := zeros
  subst z w
  simp only [l400,l401,l410,l411,l420,l421,l430,l431] at p q r u
  have hp : axisRule a e b c d f g h := rule hs (by lia) p
  have hq : axisRule b f a c d e g h := rule (by lia) (by lia) q
  have hr : axisRule c g a b d e f h := rule (by lia) (by lia) r
  have hu : axisRule d h a b c e f g := rule (by lia) (by lia) u
  have choice := single hs (by lia) hp hq hr hu
  simp only [concentrated, Prod.mk.injEq]
  lia

end Ternary.Support

namespace Ternary

theorem optimal_four_support {L : List (Box 4)} (h : Double L) (hm : L.length = 21) :
    Support.concentrated (Support.prof4 L) :=
  Support.optimal_support _ (Support.valid4 h hm)

end Ternary
