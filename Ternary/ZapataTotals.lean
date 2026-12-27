import Ternary.ZapataSum

namespace Ternary.Zapata
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
open Jacana
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}

/-! A bound for the square without squaring the error. -/

section
theorem no_wider (h : Cell L J v) (hi : i∈J) :
    eligible L v i≤Yelkouan.eligible L v i := by
  unfold eligible Yelkouan.eligible off
  rw [h.parity hi]
  apply Nat.mul_le_mul_right
  unfold cut idle
  split <;> omega

theorem restricted (h : Cell L J v) (hi : i∈J) (hp : halfAt L v=2) :
    eligible L v i ≤ Xantus.balanced L v i := by
  have h1 := no_wider h hi
  have he := Yelkouan.align_cut h hi hp
  by_cases ht : 4<loadAt L v i
  · simp [eligible,cut,ht,hp]
  have hs : Yelkouan.surcharge L v i=0 := by
    unfold Yelkouan.surcharge; split <;> omega
  omega

theorem part (h : Cell L J v) : used L J v≤account L J v := by
  refine Nat.le_trans ?_ (Yelkouan.smaller L J v)
  exact Nat.mul_le_mul_left _ (total_le J (eligible L v) (Yelkouan.eligible L v)
    (fun _ hi => no_wider h hi))

theorem first (h : Cell L J v) :
    4*used L J v≤3*account L J v+3*Xantus.drift L J v+
       J.length*Yelkouan.excessMass L v := by
  by_cases hp : halfAt L v=2
  · have h4 : countAt L v=4 := by rw [twice h.exactCover,hp]
    have h2 := total_le J (eligible L v) (Xantus.balanced L v)
      (fun _ hi => restricted h hi hp)
    have hb := Xantus.reserve h h4
    have hs : storm L v=1 := by rw [storm,h4]; decide
    unfold account held used
    rw [total_scale,hs,Nat.one_mul,Nat.one_mul]
    omega
  have z : Yelkouan.extras L J v=0 := by
    have he : Yelkouan.surcharge L v=fun _ => 0 := by
      funext i; simp [Yelkouan.surcharge,hp]
    simp [Yelkouan.extras,he,total_const]
  have he : used L J v≤Yelkouan.used L J v :=
    Nat.mul_le_mul_left _ (total_le J (eligible L v) (Yelkouan.eligible L v)
      (fun _ hi => no_wider h hi))
  have hg := Yelkouan.rate h
  omega

theorem polar {u a b r q : Nat} (ha : a≤u) (hb : b≤u)
    (h : 4*a≤3*b+3*r+u*q) :
    16*a^2≤9*b^2+21*u*r+7*u^2*q := by
  have hx := Nat.mul_le_mul_left (4*a+3*b) h
  have hy := Nat.mul_le_mul_right (3*r+u*q) (show 4*a+3*b≤7*u by omega)
  grind

theorem square_eq (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    squared L J v=used L J v^2 ∧ offSquare L J v=account L J v^2 := by
  unfold squared used offSquare account held
  rw [total_scale]
  unfold storm; split <;> simp

theorem second (h : Cell L J v) :
    16*squared L J v ≤ 9*offSquare L J v+21*J.length*Xantus.drift L J v+
       7*J.length^2*Yelkouan.excessMass L v := by
  have hb : account L J v ≤ J.length := by
    have he := heavy_first L J v
    unfold storm at he
    split at he <;> simp at he <;> omega
  obtain ⟨hs,ht⟩ := square_eq L J v
  rw [hs,ht]
  exact polar (Nat.le_trans (part h) hb) hb (first h)
end

/-! First and second moments, keeping the entire heavy surplus. -/

section
variable (P : Field L J)

theorem first_cost :
    4*P.sum (used L J)≤3*P.sum (account L J)+3*P.sum (Xantus.drift L J)+
       J.length*P.sum (Yelkouan.excessMass L) := by
  simpa only [P.add,P.mul] using P.le (fun _ hv => first hv)

theorem second_cost :
    16*P.sum (squared L J) ≤ 9*P.sum (offSquare L J)+
      21*J.length*P.sum (Xantus.drift L J)+7*J.length^2*P.sum (Yelkouan.excessMass L) := by
  simpa only [P.add,P.mul] using P.le (fun _ hv => second hv)

theorem mass (h : Cell L J v) :
    countAt L v=2*lit L v+4*storm L v+2*Yelkouan.excessMass L v := by
  unfold lit storm Yelkouan.excessMass
  rw [twice h.exactCover]
  split <;> split <;> omega

theorem full_mass :
    P.sum (countAt L)=2*P.sum (lit L)+4*P.sum (storm L)+2*P.sum (Yelkouan.excessMass L) := by
  rw [←P.mul,←P.mul,←P.mul,←P.add,←P.add]
  exact P.eqSum fun _ hv => mass hv
end

end Ternary.Zapata
