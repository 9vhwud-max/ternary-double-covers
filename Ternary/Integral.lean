import Ternary.Exclusion

/-! Integer refinement in dimensions six and seven.
The four layer tests in each dimension constrain the same histogram.
A nonconstant price on six-dimensional slices improves the resulting
seven-dimensional lower bound by one. -/

namespace Ternary
open Lower Chart

private theorem profile_six (L : List (Box 6)) :
    ∃ a b c d e f g : Nat, L.length = a+b+c+d+e+f+g ∧ ∀ w : Nat → Nat,
      total L (fun B => w (pairs B)) =
        w 0*a + w 1*b + w 2*c + w 3*d + w 4*e + w 5*f + w 6*g := by
  induction L with
  | nil => exact ⟨0,0,0,0,0,0,0,rfl,fun _ => by simp⟩
  | cons B L ih =>
    obtain ⟨a,b,c,d,e,f,g,hl,hs⟩ := ih
    have h := pairs_le B
    have hv : pairs B = 0 ∨ pairs B = 1 ∨ pairs B = 2 ∨ pairs B = 3 ∨
        pairs B = 4 ∨ pairs B = 5 ∨ pairs B = 6 := by omega
    rcases hv with hv|hv|hv|hv|hv|hv|hv
    · refine ⟨a+1,b,c,d,e,f,g,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b+1,c,d,e,f,g,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c+1,d,e,f,g,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d+1,e,f,g,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d,e+1,f,g,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d,e,f+1,g,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d,e,f,g+1,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega

set_option maxHeartbeats 1500000 in
private theorem six_step {a b c d e f g : Nat}
    (vol : 1*a+2*b+4*c+8*d+16*e+32*f+64*g = 1458)
    (size : 76 ≤ a+b+c+d+e+f+g)
    (s₀ : 129600 ≤ 2400*a+3200*b+3600*c+3120*d+1920*e+0*f+0*g)
    (t₀ : 16200 ≤ 900*a+1000*b+720*c+400*d+0*e+0*f+0*g)
    (u₀ : 2160 ≤ 360*a+320*b+120*c+0*d+0*e+0*f+0*g)
    (v₀ : 60 ≤ 30*a+20*b+0*c+0*d+0*e+0*f+0*g) :
    167 ≤ 5*a+5*b+4*c+3*d+2*e+1*f+0*g := by
  have s : 1620 ≤ 30*a+40*b+45*c+39*d+24*e := by omega
  have t : 810 ≤ 45*a+50*b+36*c+20*d := by omega
  have u : 54 ≤ 9*a+8*b+3*c := by omega
  have v : 6 ≤ 3*a+2*b := by omega
  clear s₀ t₀ u₀ v₀
  apply Nat.le_of_not_lt
  intro h
  have sm : a+b+c+d+e+f+g=76 := by lia
  have hf : f ≤ 27 := by lia
  have gl : 1068 ≤ 528*g := by lia
  have gu : 592*g ≤ 1840 := by lia
  have hg : g=3 := by lia
  have al : 10 ≤ 15*a := by lia
  have au : 123*a ≤ 486 := by lia
  have ha : a=2 := by lia
  have hb : b=4 := by lia
  lia

def price6 (k : Nat) : Nat := [5,5,4,3,2,1,0].getD k 0

theorem integral_price6 (L : List (Box 6)) (h : Double L) :
    167 ≤ total L (fun x => price6 (pairs x)) := by
  obtain ⟨a,b,c,d,e,f,g,hl,hs⟩ := profile_six L
  have hv := volume h
  rw [hs (fun k => 2^k)] at hv
  have test (F M : List Nat) := layer_sum h F M
  simp only [hs (costs 6 0 _ _)] at test
  rw [hs price6]
  have sz := cut_to_six four_cut h
  rw [hl] at sz
  exact six_step hv sz
    (test [0,0,0,4] [0,0,5]) (test [0,0,0,0,2] [0,0,0,5])
    (test [0,0,0,0,0,2] [0,0,0,0,5]) (test [0,0,0,0,0,0,1] [])

private theorem profile_seven (L : List (Box 7)) :
    ∃ a b c d e f g j : Nat, L.length = a+b+c+d+e+f+g+j ∧ ∀ w : Nat → Nat,
      total L (fun B => w (pairs B)) =
        w 0*a + w 1*b + w 2*c + w 3*d + w 4*e + w 5*f + w 6*g + w 7*j := by
  induction L with
  | nil => exact ⟨0,0,0,0,0,0,0,0,rfl,fun _ => by simp⟩
  | cons B L ih =>
    obtain ⟨a,b,c,d,e,f,g,j,hl,hs⟩ := ih
    have h := pairs_le B
    have hv : pairs B = 0 ∨ pairs B = 1 ∨ pairs B = 2 ∨ pairs B = 3 ∨
        pairs B = 4 ∨ pairs B = 5 ∨ pairs B = 6 ∨ pairs B = 7 := by omega
    rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
    · refine ⟨a+1,b,c,d,e,f,g,j,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b+1,c,d,e,f,g,j,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c+1,d,e,f,g,j,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d+1,e,f,g,j,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d,e+1,f,g,j,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d,e,f+1,g,j,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d,e,f,g+1,j,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d,e,f,g,j+1,by simp only [List.length_cons,hl]; omega,fun w => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega

set_option maxHeartbeats 1500000 in
private theorem seven_step {a b c d e f g j : Nat}
    (vol : 1*a+2*b+4*c+8*d+16*e+32*f+64*g+128*j = 4374)
    (s₀ : 226800 ≤ 4200*a+5200*b+5200*c+3840*d+1920*e+0*f+0*g+0*j)
    (t₀ : 22680 ≤ 1260*a+1320*b+840*c+400*d+0*e+0*f+0*g+0*j)
    (u₀ : 2520 ≤ 420*a+360*b+120*c+0*d+0*e+0*f+0*g+0*j)
    (v₀ : 60 ≤ 30*a+20*b+0*c+0*d+0*e+0*f+0*g+0*j)
    (size : 1596 ≤ 7*a+8*b+9*c+10*d+11*e+12*f+13*g+14*j)
    (cost : 3507 ≤ 35*a+40*b+40*c+36*d+30*e+22*f+12*g+0*j) :
    141 ≤ a+b+c+d+e+f+g+j := by
  have s : 5670 ≤ 105*a+130*b+130*c+96*d+48*e := by omega
  have t : 1134 ≤ 63*a+66*b+42*c+20*d := by omega
  have u : 42 ≤ 7*a+6*b+2*c := by omega
  have v : 6 ≤ 3*a+2*b := by omega
  clear s₀ t₀ u₀ v₀
  apply Nat.le_of_not_lt
  intro h
  have ha : a=0 := by lia
  have hb : b=3 := by lia
  have hc : c=12 := by lia
  have hd : d=22 := by lia
  have he : e=34 := by lia
  lia

/-- A strict improvement over lifting the six-dimensional size alone. -/
theorem integral_seven {L : List (Box 7)} (h : Double L) : 141 ≤ L.length := by
  obtain ⟨a,b,c,d,e,f,g,j,hl,hs⟩ := profile_seven L
  have hv := volume h
  rw [hs (fun k => 2^k)] at hv
  have test (F M : List Nat) := layer_sum h F M
  simp only [hs (costs 7 0 _ _)] at test
  have sz := lift_cost (fun _ => 1) 76 (fun A hA => by
    rw [total_const, Nat.one_mul]
    exact cut_to_six four_cut hA) L h
  have pc := lift_cost price6 167 integral_price6 L h
  rw [hs (fun k => (7-k)*1 + 2*k*1)] at sz
  rw [hs (fun k => (7-k)*price6 k + 2*k*price6 (k-1))] at pc
  rw [hl]
  exact seven_step hv
    (test [0,0,0,0,4] [0,0,0,5]) (test [0,0,0,0,0,2] [0,0,0,0,5])
    (test [0,0,0,0,0,0,2] [0,0,0,0,0,5]) (test [0,0,0,0,0,0,0,1] []) sz pc

end Ternary
