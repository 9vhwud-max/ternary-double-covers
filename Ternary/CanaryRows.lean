import Ternary.CanaryBalance

/-! Line and edge tests applied before assigning the four remaining triples. -/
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
def reach (a b c e d f g u h v : Nat) :=
  decide (6≤a+2*b+2*(Wren.room a b c e+Wren.room a b d f+Wren.room a b g u+Wren.room a b h v))

def degreeOK (p q : Seat) :=
  reach p.n p.x.a q.n q.x.a p.x.b p.x.e p.x.c p.x.f p.x.d p.x.g &&
  reach p.n p.x.b q.n q.x.b p.x.a p.x.e p.x.c p.x.h p.x.d p.x.i &&
  reach p.n p.x.c q.n q.x.c p.x.a p.x.f p.x.b p.x.h p.x.d p.x.j &&
  reach p.n p.x.d q.n q.x.d p.x.a p.x.g p.x.b p.x.i p.x.c p.x.j &&
  reach p.n q.n p.x.a q.x.a p.x.b q.x.b p.x.c q.x.c p.x.d q.x.d

theorem degree_ok (h : Double L) (fr : Five s i j k l) :
    degreeOK (old L i j k l) (fresh L s i j k l)=true := by
  have t (x) := Wren.row_price h x
  have u := t i; have v := t j; have w := t k; have z := t l; have d := t s
  have ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  simp only [Zinc.five_sum fr,Wren.tariff,si,sj,sk,sl,ij,ik,il,jk,jl,kl,
    si.symm,sj.symm,sk.symm,sl.symm,ij.symm,ik.symm,il.symm,jk.symm,jl.symm,kl.symm,
    ite_true,ite_false,Nat.add_zero,Nat.zero_add,
    Xij_symm L j i,Xij_symm L k i,Xij_symm L k j,Xij_symm L l i,Xij_symm L l j,
    Xij_symm L l k,Xij_symm L i s,Xij_symm L j s,Xij_symm L k s,Xij_symm L l s] at u v w z d
  simp only [degreeOK,Bool.and_eq_true]
  exact ⟨⟨⟨⟨decide_eq_true u,decide_eq_true v⟩,decide_eq_true w⟩,decide_eq_true z⟩,decide_eq_true d⟩

def lineOK (a b : Nat) := decide (a=0 → b≠1)

def lineCounts (p q : Seat) :=
  let b := lines p q
  lineOK p.n q.n && lineOK p.n p.x.a && lineOK p.n p.x.b && lineOK p.n p.x.c &&
  lineOK p.n p.x.d && decide (10*p.n+4*b≤60 ∧ 10≤3*p.n+2*b)

def support (p q : Seat) :=
  walls p && allowed p.n q.n p.x.a q.x.a && allowed p.n q.n p.x.b q.x.b &&
  allowed p.n q.n p.x.c q.x.c && allowed p.n q.n p.x.d q.x.d

theorem Thin.lineCounts_ok (h : Thin L) (fr : Five s i j k l) :
    lineCounts (old L i j k l) (fresh L s i j k l)=true := by
  have v (x : Fin 5) : lineOK (C L 0) (Xi L x)=true :=
    decide_eq_true (fun z => Xi_no_one h.double z x)
  simp only [lineCounts,Bool.and_eq_true,(totals L fr).1]
  exact ⟨⟨⟨⟨⟨v s,v i⟩,v j⟩,v k⟩,v l⟩,decide_eq_true ⟨h.limit.2,h.limit.1⟩⟩

theorem support_ok (h : Double L) (fr : Five s i j k l) :
    support (old L i j k l) (fresh L s i j k l)=true := by
  have n {x y : Fin 5} (w : x≠y) :
      allowed (C L 0) (Xi L x) (Xi L y) (Xij L x y)=true :=
    decide_eq_true (fun u a b => Wren.no_lone_pair h u w a b)
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  simp only [support,walls,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨n ij,n ik⟩,n il⟩,n jk⟩,n jl⟩,n kl⟩,n si⟩,n sj⟩,n sk⟩,n sl⟩

end Ternary.Canary
