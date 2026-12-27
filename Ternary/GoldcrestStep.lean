import Ternary.GoldcrestGraph

/-! One-coordinate exits preserving the middle box of an induced path. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

def Step : {j : Nat} → Point j → Point j → Prop
  | 0, _, _ => False
  | _+1, x, y => (x.1≠y.1 ∧ x.2=y.2) ∨ (x.1=y.1 ∧ Step x.2 y.2)

/-- Leaving b inside c by changing just one coordinate. Every box
meeting b that hits the new point also hit the initial point. -/
def Exit (b c : Box j) :=
  ∃ x y, Step x y ∧ hit b x=1 ∧ hit c x=1 ∧ hit b y=0 ∧ hit c y=1 ∧
     ∀ z, Meet b z → hit z y=1 → hit z x=1

theorem escape_front {b c : Box (j+1)} {x : Point (j+1)} {v : Fin 3}
    (hb : hit b x=1) (hc : hit c x=1) (hs : b.1=.one x.1)
    (ht : c.1.hit v=1) (hv : v≠x.1) : Exit b c := by
  refine ⟨x,(v,x.2),.inl ⟨Ne.symm hv,rfl⟩,hb,hc,?_,?_,?_⟩
  · simp [hit,hs,Side.hit,hv]
  · simp [hit,ht,(hit_split hc).2]
  rintro z ⟨u,hb',hz⟩ he
  have hu : u.1=x.1 := by simpa [hs,Side.hit] using (hit_split hb').1
  have hh := (hit_split hz).1
  rw [hu] at hh
  have hm : hit z.2 x.2=1 := (hit_split he).2
  simp [hit,hh,hm]

theorem escape_back {b c : Box (j+1)} {a : Fin 3}
    (hs : b.1.hit a=1) (ht : c.1.hit a=1) (h : Exit b.2 c.2) : Exit b c := by
  obtain ⟨x,y,hd,hb,hc,hb',hc',hz⟩ := h
  refine ⟨(a,x),(a,y),.inr ⟨rfl,hd⟩,?_,?_,?_,?_,?_⟩
  · simp [hit,hs,hb]
  · simp [hit,ht,hc]
  · simp [hit,hs,hb']
  · simp [hit,ht,hc']
  intro z hm he
  have hg : z.1.hit a=1 := (hit_split he).1
  have hh := hz z.2 (tail_meet hm) (hit_split he).2
  simp [hit,hg,hh]

theorem split_sides (s t : Side) (a b : Fin 3)
    (ha : s.hit a=1) (hb : t.hit b=1) (hn : ¬∃ v, s.hit v=1 ∧ t.hit v=1) :
    a≠b ∧ (s=.one a ∨ t=.one b) := by
  cases s <;> cases t <;> rename_i u v <;> revert ha hb hn <;> revert a b u v <;> decide

end Ternary.Goldcrest
