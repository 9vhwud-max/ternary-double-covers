import Ternary.AlbatrossCut

/-! A positive spoke forces two nonminimum letters at the centre. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Sora (Hub)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
open Zinc (Keeps Five)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}
open Wren

theorem two (H : Hub L s o) (v : Z) : C (restrictList L s v) 0=2 := by
  have t := empty_faces L s
  simp only [sum3,H.noPoints,H.center] at t
  have y (w) : C (restrictList L s w) 0≤2 := by
    have := one_cut L s w
    have := empty_even (restrict_double H.double s w)
    have := H.noPoints
    have := H.center
    omega
  have := y 0; have := y 1; have := y 2
  rcases Sora.three v with rfl|rfl|rfl <;> omega

theorem paid {A : List (Box 4)} {a b c d : Fin 4}
    (h : Double A) (z : C A 0=2) (fr : Joint.Frame a b c d) :
    40≤price (label A a b c d) ∨
      (price (label A a b c d)=32 ∧ card1 (label A a b c d)=0) := by
  have f := labelled A fr
  unfold price; rw [f.1,f.2]
  have v := Yarrow.first_three h
  have w := Chart.volume h
  rw [Yarrow.sum4] at w
  change 1*C A 0+2*C A 1+4*C A 2+8*C A 3+16*C A 4=162 at w
  by_cases q : 7*C A 0+6*C A 1+4*C A 2=46
  · have ⟨ab,ac,ad,bc,bd,cd,_⟩ := fr
    have i := ((Zinc.pattern h fr q (.inl z)).1 z).1
    have j := ((Zinc.pattern h (Zinc.frame_intro ab.symm bc bd ac ad cd) q (.inl z)).1 z).1
    have k := ((Zinc.pattern h (Zinc.frame_intro ac.symm bc.symm cd ab ad bd) q (.inl z)).1 z).1
    have l := ((Zinc.pattern h (Zinc.frame_intro ad.symm bd.symm cd.symm ab ac bc) q (.inl z)).1 z).1
    have m := sum_Xi A
    rw [four_sum fr] at m
    omega
  omega

def central (p q : Ten) :=
  decide (96≤price p+2*price q ∧ (card1 q=0 ∨ 112≤price p+2*price q))

theorem join_centre {p q x y z : Ten}
    (a : Join p q x y z) (b : card1 p=0)
    (u : 40≤price x ∨ (price x=32 ∧ card1 x=0))
    (v : 40≤price y ∨ (price y=32 ∧ card1 y=0))
    (w : 40≤price z ∨ (price z=32 ∧ card1 z=0)) :
    central p q=true := by
  have k : card1 x+card1 y+card1 z=card1 p+2*card1 q ∧
     card1 x≤card1 p+card1 q ∧ card1 y≤card1 p+card1 q ∧
     card1 z≤card1 p+card1 q := by
    unfold Join Spruce.Rib at a; unfold card1; omega
  have := a.total
  apply decide_eq_true; omega

theorem focus (fr : Five s i j k l) : Five l s i j k := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
  refine ⟨sl.symm,il.symm,jl.symm,kl.symm,si,sj,sk,ij,ik,jk,?_⟩
  intro t; rcases all t with g|g|g|g|g <;> simp [g]

theorem center_rule (H : Hub L s o) (fr : Five s i j k l) :
    central (outside L i j k l) (inside L s i j k l)=true := by
  obtain ⟨d,a,b,c,dl,ai,bj,ck,ad,ab,ac,db,dc,bc,_⟩ := Zinc.remaining (focus fr)
  have f := Zinc.frame_intro ab ac ad bc db.symm dc.symm
  have r (v : Z) := paid (restrict_double H.double s v) (two H v) f
  refine join_centre (actual L (focus fr) ai bj ck dl) ?_ (r 0) (r 1) (r 2)
  obtain ⟨si,sj,sk,sl,_⟩ := fr
  simp [card1,outside,H.rest i si.symm,H.rest j sj.symm,H.rest k sk.symm,H.rest l sl.symm]

end Ternary.Albatross
