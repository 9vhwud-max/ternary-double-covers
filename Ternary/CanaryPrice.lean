import Ternary.CanaryTariff

/-! Three further prices on scarce supports. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
def tax2 (x : Seat) :=
  (deuce x.x.e+deuce x.x.f+deuce x.x.g+deuce x.x.h+deuce x.x.i+deuce x.x.j)+
  2*(quad x.n)

def fund2 (p q : Seat) :=
  (potdeuce p.x.e q.x.e+potdeuce p.x.f q.x.f+potdeuce p.x.g q.x.g+potdeuce p.x.h q.x.h+potdeuce p.x.i q.x.i+potdeuce p.x.j q.x.j)+
  2*(potquad p.n q.n)

theorem real2 (h : Real x) : 2*54≤2*bill x+8*tax2 x := by
  obtain ⟨n,t⟩ := h.start
  by_cases e : bill x=46
  · have u : (bank.all fun z => decide (2≤tax2 z))=true := by decide +kernel
    have := of_decide_eq_true (List.all_eq_true.mp u x (h.tight e))
    omega
  omega

theorem enough2 (h : Meet p q x y z) : tax2 x+tax2 y+tax2 z≤fund2 p q := by
  obtain ⟨_,_,_,_,he,hf,hg,hh,hi,hj⟩ := h.inside
  have v3_0 := deuce_sum he
  have v3_1 := deuce_sum hf
  have v3_2 := deuce_sum hg
  have v3_3 := deuce_sum hh
  have v3_4 := deuce_sum hi
  have v3_5 := deuce_sum hj
  have v6_0 := quad_sum h.points
  unfold tax2 fund2; omega

def tax3 (x : Seat) :=
  2*(trio x.x.a+trio x.x.b+trio x.x.c+trio x.x.d)+
  (quad x.x.e+quad x.x.f+quad x.x.g+quad x.x.h+quad x.x.i+quad x.x.j)+
  2*(sext x.n)

def fund3 (p q : Seat) :=
  2*(pottrio p.x.a q.x.a+pottrio p.x.b q.x.b+pottrio p.x.c q.x.c+pottrio p.x.d q.x.d)+
  (potquad p.x.e q.x.e+potquad p.x.f q.x.f+potquad p.x.g q.x.g+potquad p.x.h q.x.h+potquad p.x.i q.x.i+potquad p.x.j q.x.j)+
  2*(potsext p.n q.n)

theorem real3 (h : Real x) : 2*54≤2*bill x+8*tax3 x := by
  obtain ⟨n,t⟩ := h.start
  by_cases e : bill x=46
  · have u : (bank.all fun z => decide (2≤tax3 z))=true := by decide +kernel
    have := of_decide_eq_true (List.all_eq_true.mp u x (h.tight e))
    omega
  omega

theorem enough3 (h : Meet p q x y z) : tax3 x+tax3 y+tax3 z≤fund3 p q := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj⟩ := h.inside
  have v0_0 := trio_sum ha
  have v0_1 := trio_sum hb
  have v0_2 := trio_sum hc
  have v0_3 := trio_sum hd
  have v1_0 := quad_sum he
  have v1_1 := quad_sum hf
  have v1_2 := quad_sum hg
  have v1_3 := quad_sum hh
  have v1_4 := quad_sum hi
  have v1_5 := quad_sum hj
  have v7_0 := sext_sum h.points
  unfold tax3 fund3; omega

def tax4 (x : Seat) :=
  (trio x.x.e+trio x.x.f+trio x.x.g+trio x.x.h+trio x.x.i+trio x.x.j)+
  3*(deuce x.n)+
  (face x.x.a+face x.x.b+face x.x.c+face x.x.d)

def fund4 (p q : Seat) :=
  (pottrio p.x.e q.x.e+pottrio p.x.f q.x.f+pottrio p.x.g q.x.g+pottrio p.x.h q.x.h+pottrio p.x.i q.x.i+pottrio p.x.j q.x.j)+
  3*(potdeuce p.n q.n)+
  (potface p.x.a q.x.a+potface p.x.b q.x.b+potface p.x.c q.x.c+potface p.x.d q.x.d)

theorem real4 (h : Real x) : 5*54≤5*bill x+8*tax4 x := by
  obtain ⟨n,t⟩ := h.start
  by_cases e : bill x=46
  · have u : (bank.all fun z => decide (5≤tax4 z))=true := by decide +kernel
    have := of_decide_eq_true (List.all_eq_true.mp u x (h.tight e))
    omega
  omega

theorem enough4 (h : Meet p q x y z) : tax4 x+tax4 y+tax4 z≤fund4 p q := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj⟩ := h.inside
  have v4_0 := trio_sum he
  have v4_1 := trio_sum hf
  have v4_2 := trio_sum hg
  have v4_3 := trio_sum hh
  have v4_4 := trio_sum hi
  have v4_5 := trio_sum hj
  have v5_0 := deuce_sum h.points
  have v8_0 := face_sum ha
  have v8_1 := face_sum hb
  have v8_2 := face_sum hc
  have v8_3 := face_sum hd
  unfold tax4 fund4; omega

end Ternary.Canary
