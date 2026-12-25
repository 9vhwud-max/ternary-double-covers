import Ternary.CanaryCoins

/-! Two prices for minimum letters. -/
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
def tax0 (x : Seat) :=
  (deuce x.x.e+deuce x.x.f+deuce x.x.g+deuce x.x.h+deuce x.x.i+deuce x.x.j)+
  4*(deuce x.n)+
  4*(quad x.n)+
  2*(face x.x.a+face x.x.b+face x.x.c+face x.x.d)+
  (face x.x.e+face x.x.f+face x.x.g+face x.x.h+face x.x.i+face x.x.j)

def fund0 (p q : Seat) :=
  (potdeuce p.x.e q.x.e+potdeuce p.x.f q.x.f+potdeuce p.x.g q.x.g+potdeuce p.x.h q.x.h+potdeuce p.x.i q.x.i+potdeuce p.x.j q.x.j)+
  4*(potdeuce p.n q.n)+
  4*(potquad p.n q.n)+
  2*(potface p.x.a q.x.a+potface p.x.b q.x.b+potface p.x.c q.x.c+potface p.x.d q.x.d)+
  (potface p.x.e q.x.e+potface p.x.f q.x.f+potface p.x.g q.x.g+potface p.x.h q.x.h+potface p.x.i q.x.i+potface p.x.j q.x.j)

theorem real0 (h : Real x) : 16*54≤16*bill x+8*tax0 x := by
  obtain ⟨n,t⟩ := h.start
  by_cases e : bill x=46
  · have u : (bank.all fun z => decide (16≤tax0 z))=true := by decide +kernel
    have := of_decide_eq_true (List.all_eq_true.mp u x (h.tight e))
    omega
  omega

theorem enough0 (h : Meet p q x y z) : tax0 x+tax0 y+tax0 z≤fund0 p q := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj⟩ := h.inside
  have v3_0 := deuce_sum he
  have v3_1 := deuce_sum hf
  have v3_2 := deuce_sum hg
  have v3_3 := deuce_sum hh
  have v3_4 := deuce_sum hi
  have v3_5 := deuce_sum hj
  have v5_0 := deuce_sum h.points
  have v6_0 := quad_sum h.points
  have v8_0 := face_sum ha
  have v8_1 := face_sum hb
  have v8_2 := face_sum hc
  have v8_3 := face_sum hd
  have v9_0 := face_sum he
  have v9_1 := face_sum hf
  have v9_2 := face_sum hg
  have v9_3 := face_sum hh
  have v9_4 := face_sum hi
  have v9_5 := face_sum hj
  unfold tax0 fund0; omega

def tax1 (x : Seat) :=
  (trio x.x.a+trio x.x.b+trio x.x.c+trio x.x.d)+
  3*(quad x.x.e+quad x.x.f+quad x.x.g+quad x.x.h+quad x.x.i+quad x.x.j)+
  2*(quad x.n)+
  4*(sext x.n)+
  (face x.x.a+face x.x.b+face x.x.c+face x.x.d)

def fund1 (p q : Seat) :=
  (pottrio p.x.a q.x.a+pottrio p.x.b q.x.b+pottrio p.x.c q.x.c+pottrio p.x.d q.x.d)+
  3*(potquad p.x.e q.x.e+potquad p.x.f q.x.f+potquad p.x.g q.x.g+potquad p.x.h q.x.h+potquad p.x.i q.x.i+potquad p.x.j q.x.j)+
  2*(potquad p.n q.n)+
  4*(potsext p.n q.n)+
  (potface p.x.a q.x.a+potface p.x.b q.x.b+potface p.x.c q.x.c+potface p.x.d q.x.d)

theorem real1 (h : Real x) : 6*54≤6*bill x+8*tax1 x := by
  obtain ⟨n,t⟩ := h.start
  by_cases e : bill x=46
  · have u : (bank.all fun z => decide (6≤tax1 z))=true := by decide +kernel
    have := of_decide_eq_true (List.all_eq_true.mp u x (h.tight e))
    omega
  omega

theorem enough1 (h : Meet p q x y z) : tax1 x+tax1 y+tax1 z≤fund1 p q := by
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
  have v6_0 := quad_sum h.points
  have v7_0 := sext_sum h.points
  have v8_0 := face_sum ha
  have v8_1 := face_sum hb
  have v8_2 := face_sum hc
  have v8_3 := face_sum hd
  unfold tax1 fund1; omega

end Ternary.Canary
