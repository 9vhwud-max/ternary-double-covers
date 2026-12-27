import Ternary.ZapataTotals

namespace Ternary.Zapata
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
open Jacana
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}

/-! On an even line a payee uses two light units or surplus. -/

section
def burden (e l a : Nat) := big a*(cut a e*l)

theorem one_light (b c e : Nat) (he : 1+b+c=e) (hb : 2*b≤e) (hc : 2*c≤e)
    (hp : e%2=0) (hq : e≠2) :
    2*(burden e 1 1+burden e 1 b+burden e 1 c) ≤
      oneBit 1+oneBit b+oneBit c+(1-2)+(b-2)+(c-2) := by
  have ht : b+1=c ∨ c+1=b := by omega
  have leading (x y : Nat) (h : x+1=y) (hy : 1+x+y=e) :
      2*(burden e 1 1+burden e 1 x+burden e 1 y) ≤
      oneBit 1+oneBit x+oneBit y+(1-2)+(x-2)+(y-2) := by
    by_cases h1 : x=1
    · have h2 : y=2 := by omega
      have h3 : e=4 := by omega
      rw [h1,h2,h3]; decide
    by_cases h2 : x=2
    · have h3 : y=3 := by omega
      have h4 : e=6 := by omega
      rw [h2,h3,h4]; decide
    have hx := show 3≤x by omega
    have h11 : oneBit 1=1 := by decide
    simp [burden,big,cut,idle,hp,show 2≤x by omega,show 2≤y by omega,h2,show y≠2 by omega]
    omega
  rcases ht with q|q
  · exact leading b c q he
  have := leading c b q (by omega)
  omega

theorem light_charge (a b c e : Nat) (eq : a+b+c=e)
    (ha : 2*a≤e) (hb : 2*b≤e) (hc : 2*c≤e) :
    let l := if a=1 ∨ b=1 ∨ c=1 then 1 else 0
    2*(rimBit e a+rimBit e b+rimBit e c)+
      (tollBit e a+tollBit e b+tollBit e c)+
      2*(burden e l a+burden e l b+burden e l c) ≤
      oneBit a+oneBit b+oneBit c+((a-2)+(b-2)+(c-2)) := by
  have t := plain_sum a b c e eq ha hb hc
  dsimp only
  split
  · rename_i hl
    by_cases he : e=2
    · have hz (x : Nat) (h : 2*x≤e) : burden e 1 x=0 := by
        simp [burden,big,show ¬2≤x by omega]
      rw [hz a ha,hz b hb,hz c hc]; omega
    by_cases hp : e%2=0
    · simp only [tollBit,hp,rimBit,he,and_false,ite_false,Nat.mul_zero]
      rcases hl with rfl|rfl|rfl
      · have := one_light b c e eq hb hc hp he; omega
      · have := one_light a c e (by omega) ha hc hp he; omega
      have := one_light a b e (by omega) ha hb hp he; omega
    have hz (x : Nat) : burden e 1 x=0 := by
      unfold burden cut idle
      split <;> simp [show e%2=1 by omega]
    rw [hz,hz,hz]; omega
  simp only [burden,Nat.mul_zero]; omega
end

/-! The idle charges share the budget for lines of sum two. -/

section
theorem on_row (h : Cell L J v) (hi : i∈J) :
    lineSum i (fun w => 2*rim L w i+lit L w*live L w i+2*credit L w i) v ≤
    lineSum i (fun w => lit L w+Yelkouan.excessMass L w) v := by
  have e := light_charge (halfAt L (child v i 0)) (halfAt L (child v i 1))
    (halfAt L (child v i 2)) (loadAt L v i) rfl
    (line_cap h hi 0) (line_cap h hi 1) (line_cap h hi 2)
  have st (a : Ink) :
      (fun u => halfAt L (child (child v i a) i u))=(fun u => halfAt L (child v i u)) := by
    funext t; unfold child; rw [put_twice]
  rw [line_add,line_add,line_scale,line_scale,line_add]
  simp only [lineSum,sum3,rim,lit,steady,twice h.exactCover,read_index h hi,credit,
    storm_big h.exactCover,eligible,st,Yelkouan.excessMass]
  exact e

theorem shared (P : Field L J) :
    2*P.sum (rims L J)+P.sum (lightDegree L J)+2*P.sum (used L J) ≤
    J.length*(P.sum (lit L)+P.sum (Yelkouan.excessMass L)) := by
  have z (i : Fin d) (hi : i∈J) :
      P.sum (fun w => 2*rim L w i+lit L w*live L w i+2*credit L w i)≤
        P.sum (fun w => lit L w+Yelkouan.excessMass L w) :=
    P.transfer hi (fun _ h => on_row h hi)
  have t := total_le _ _ _ z
  rw [←P.swap,total_const,Nat.mul_comm (P.sum _)] at t
  simp only [credit,total_plus,total_scale,P.add,P.mul] at t
  exact t
end

end Ternary.Zapata
