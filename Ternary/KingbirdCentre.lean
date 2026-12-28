import Ternary.KingbirdMatching

/-! The rank-one occurrences point along one of two unmarked rear axes. -/
namespace Ternary.Kingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Profile.away (r : Profile L) (n : Ready L i) : nPair L i 1=0 := by
  obtain ⟨u,g⟩ := n
  rcases line_switch r.cov r.point r.lines i with p|p
  · exact p
  obtain ⟨v,w,a,b,c⟩ := Sora.other u
  have x : C (restrictList L i u) 0=0 := (Chough.listed r.cov g).1
  have z : faceSum L i 0=nGap L i 0+2*nPair L i 1 := Chough.transfer L i 0
  change sum3 (fun y => C (restrictList L i y) 0)=_ at z
  rw [Sora.perm3 _ a b c] at z
  have k := halves L i 0
  have y := r.point
  have floor (v : Letter) : C (restrictList L i v) 0≤2 := by
    have q := Chough.cap L i v 0
    change C (restrictList L i v) 0 ≤ nGap L i 0+nPair L i 1 at q
    have := vol5 (restrict_double r.cov i v)
    omega
  have := floor v; have := floor w
  omega

theorem Profile.central (r : Profile L) (p : nPair L i 1=3) :
    nPair L i 2≤3 ∧ ∀ j, j≠i → nPair L j 1=0 := by
  obtain ⟨s,f,q⟩ := Birch.charge r.cov r.point r.lines
  rw [Thornbill.line_eq] at p
  have g : i=s := by
    apply Classical.byContradiction; intro n
    have := q.off i n
    omega
  subst s
  rw [two_deg]
  have := q.hub
  have := r.edges
  exact ⟨by omega,fun j n => (Thornbill.line_eq L j).trans (q.off j n)⟩

theorem central_rear (D : Hinge) (m : D.L.length=78) :
    nPair D.L D.s 1=0 ∧ nPair D.L D.a 1=0 ∧
    nPair D.L D.t 1=0 ∧ nPair D.L D.j 1=0 ∧
    (nPair D.L D.b 1=3 ∨ nPair D.L D.c 1=3) := by
  have p := prof D m
  have q := (J_four D m).1
  have r := pair_below D.L D.t D.j
  have k := pair_below D.L D.j D.t
  rw [Xij_symm] at k
  have high (i : I) (e : 4≤nPair D.L i 2) : nPair D.L i 1=0 := by
    rcases line_switch p.cov p.point p.lines i with y|y
    · exact y
    have := (p.central y).1
    omega
  have hs := p.away (marked_one D.one)
  have ha := p.away (marked_one D.two)
  have ht := high D.t (by omega)
  have hj := high D.j (by omega)
  refine ⟨hs,ha,ht,hj,?_⟩
  obtain ⟨i,u,_⟩ := Joint.star p.cov p.point p.lines
  rw [← Thornbill.line_eq] at u
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := D.order
  rcases all i with l|l|l|l|l|l <;> rw [l] at u <;> omega

end Ternary.Kingbird
