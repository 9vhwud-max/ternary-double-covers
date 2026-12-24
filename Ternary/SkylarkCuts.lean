import Ternary.SkylarkDepth

/-! All eighteen sections are forced to the top-count boundary simultaneously. -/
namespace Ternary.Skylark
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch

open Hazel

variable {L : List (Box 6)}

def weight (B : List (Box 5)) := B.length+C B 5

theorem weight_scale {B : List (Box 5)} (h : Double B) :
    16*weight B = 486+low (C B 0) (C B 1) (C B 2) (C B 3) := by
  have q := sum5 B (fun _ => 1)
  rw [total_const] at q
  have := vol5 h
  unfold weight low
  omega

theorem joint_weight (h : Double L) :
    16*sumCuts weight L =
      8748 + (90*C L 0 + 100*C L 1 + 104*C L 2 + 96*C L 3 + 64*C L 4) := by
  have u : sumCuts (fun B => 16*weight B) L =
      sumCuts (fun B => 486+low (C B 0) (C B 1) (C B 2) (C B 3)) L := by
    unfold sumCuts
    apply congrArg sumI; funext i; apply congrArg sum3; funext v
    exact weight_scale (restrict_double h i v)
  unfold low at u
  rw [cut_mul,cut_add,cut_add,cut_add,cut_add,cut_mul,cut_mul,cut_mul,cut_mul] at u
  have z : sumCuts (d:=5) (fun _ => 486) L = 8748 := by
    simp only [sumCuts,sum3,Wagtail.p_one]
  rw [z] at u
  unfold sumCuts at u
  rw [all_axes,all_axes,all_axes,all_axes] at u
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul] at u
  unfold sumCuts; rw [u]; omega

theorem min_weight (h : Double L) :
    sumCuts weight L = 828 ↔ ∀ i v, weight (restrictList L i v) = 46 := by
  have t (i : Fin 6) : 138 ≤ sum3 (fun v => weight (restrictList L i v)) := by
    have p (v) : 46 ≤ weight (restrictList L i v) := top (restrict_double h i v)
    simp only [sum3]; have := p 0; have := p 1; have := p 2; omega
  constructor
  · intro e i v
    let J (i : Fin 6) := sum3 (fun v => weight (restrictList L i v))-138
    have a (i : Fin 6) : J i+138 = sum3 (fun v => weight (restrictList L i v)) :=
      Nat.sub_add_cancel (t i)
    have g := congrArg sumI (funext a)
    rw [sumI_add,show sumI (fun _ : Fin 6 => 138)=828 from rfl] at g
    unfold sumCuts at e
    rw [e] at g
    have := sumI_ge J i
    have x : J i = 0 := by omega
    have b := a i
    rw [x] at b
    have u (w) : 46 ≤ weight (restrictList L i w) := top (restrict_double h i w)
    have := u 0; have := u 1; have := u 2
    simp only [sum3] at b; rcases Sora.three v with rfl|rfl|rfl <;> omega
  intro e
  unfold sumCuts
  simp only [e]; rfl

theorem entire_face (h : Double L) (a : C L 0=2) (b : C L 1=0) (m : L.length=78) :
    C L 6=4 ↔ ∀ i v, weight (restrictList L i v) = 46 := by
  rw [← min_weight h]
  obtain ⟨k,v,z,x,y,w,_,g,_,p,r⟩ := point_loss h a b m
  have u := joint_weight h
  omega

end Ternary.Skylark
