import Ternary.CanaryLook

/-! Two intersection obstructions using genuine common cuts. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest actual outside inside
  focus second_frame)
open Spruce (Rib)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {s i j k l : Fin 5}
variable {p q x y z : Seat}
def bar (x : Seat) :=
  decide (x.n=2 ∧ x.x.a=0 ∧ x.x.b=0 ∧ x.x.c=0 ∧ x.x.d=0 ∧
    x.x.e=0 ∧ x.x.f=0 ∧ x.x.g=4)
def wall (x : Seat) := decide (x.x.d+x.x.g≤1)

theorem matching_conflict (h : Double L)
    (p : Seen L s i j k l bar) (q : Seen L i s j k l wall) : False := by
  obtain ⟨a,b,c,d,ai,_,_,dl,u,r,g⟩ := p
  obtain ⟨w,x,y,z,ws,_,_,zl,v,t,f⟩ := q
  unfold bar at g
  replace g := of_decide_eq_true g
  simp only [column,sample,label] at g
  unfold wall at f
  replace f := of_decide_eq_true f
  simp only [column,sample,label] at f
  obtain ⟨n,sa,sb,sc,sd,ab,ac,ad⟩ := g
  have m := Albatross.bar (restrict_double h s r) n u sa sb sc sd ab ac ad t
  have j₁ := u.2.2.1
  have j₂ := v.2.2.1
  rw [Albatross.swap_cut L ai dl ws zl j₁ j₂ r t] at m
  have := Y_cap (restrictList L i t) w z j₂ r
  omega

def rowCap (x : Seat) := decide (x.x.b+x.x.e≤2 ∧ x.x.c+x.x.f≤2)
def colCap (x : Seat) := decide (x.n+2*x.x.a≤2 ∧ x.x.d+x.x.g≤2)

/-- At an intersection where each line count is at most two,
there must be points. Otherwise no line count may be one, contradicting parity. -/
theorem at_cell {A : List (Box 4)} {w x y z : Fin 4}
    (h : Double A) (g : Joint.Frame w x y z) (r : Z)
    (sx : Y A w x r≤2) (sy : Y A w y r≤2) (sz : Y A w z r≤2) :
    2≤C (restrictList A w r) 0 := by
  have h' := restrict_double h w r
  have := Wren.empty_even h'
  by_cases e : C (restrictList A w r) 0=0
  · have u := Wren.low_parity h'
    rw [e,← sumY A w r,four_sum g,Wren.diag] at u
    have := Wren.no_unit h w x r e
    have := Wren.no_unit h w y r e
    have := Wren.no_unit h w z r e
    omega
  omega

theorem two_rows (h : Double L)
    (p : Cut L s i j k l (Two rowCap)) (q : Seen L i s j k l colCap) : False := by
  obtain ⟨a,b,c,d,ai,bj,ck,_,f,r,u,_,ru,e⟩ := p
  obtain ⟨w,x,y,z,ws,xj,yk,_,g,t,v⟩ := q
  let A := restrictList L i t
  have hA : Double A := restrict_double h i t
  unfold colCap at v
  replace v := of_decide_eq_true v
  simp only [column,sample,label] at v
  change C A 0+2*Xi A w≤2 ∧ Xi A z+Xij A w z≤2 at v
  have ⟨ab,ac,_⟩ := f
  have ⟨wx,wy,wz,_⟩ := g
  have step (o : Z) (k : rowCap (column L s a b c d o)=true) :
      2≤C (restrictList A w o) 0 := by
    unfold rowCap at k
    replace k := of_decide_eq_true k
    simp only [column,sample,label] at k
    have t₁ := Y_cap (restrictList L s o) a b ab t
    have t₂ := Y_cap (restrictList L s o) a c ac t
    rw [Albatross.swap_cut L ai bj ws xj ab wx o t] at t₁
    rw [Albatross.swap_cut L ai ck ws yk ac wy o t] at t₂
    exact at_cell hA g o (Nat.le_trans t₁ k.1) (Nat.le_trans t₂ k.2)
      (Nat.le_trans (Y_cap A w z wz o) v.2)
  obtain ⟨p₁,p₂⟩ := Bool.and_eq_true_iff.mp e
  have := step r p₁; have := step u p₂
  have sum := Wren.empty_faces A w
  simp only [sum3] at sum
  rcases Sora.three r with er|er|er <;> rcases Sora.three u with eu|eu|eu <;>
    subst r u <;> first | contradiction | omega

end Ternary.Canary
