import Ternary.VireoDiameter

namespace Ternary.Vireo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover
variable {d a z t : Nat} {L R : List (Box d)} {b e : Box d}
  {I J : List (Fin d)} {c v : Window d} {f h g : Weight d}

/-! Exponential gain from unused packets. -/

section
theorem bernoulli (u h n : Nat) :
    (u+n*h)*u^n ≤ u*(u+h)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_le_mul_right (u+h) ih
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

theorem step_up (ha : 1≤a) :
    2*fogMass a^(a+2) ≤ cubeMass a^(a+2) := by
  apply Nat.le_of_mul_le_mul_left _ (fog_pos a)
  have he : cubeMass a = fogMass a+a := by unfold cubeMass fogMass; grind
  rw [he]
  have hg : 2*fogMass a ≤ fogMass a+(a+2)*a := by unfold fogMass; grind
  exact Nat.le_trans (by rw [←Nat.mul_assoc,Nat.mul_comm _ 2]; exact Nat.mul_le_mul_right _ hg)
    (bernoulli _ _ _)

theorem amplify {k l : Nat} (ha : 1≤a) (hl : (a+2)*(2*k) ≤ l) :
    (2^k)^2*fogMass a^l ≤ cubeMass a^l := by
  have hh := Nat.pow_le_pow_left (step_up ha) (2*k)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul, Nat.mul_comm 2 k,Nat.pow_mul 2 k 2] at hh
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  rw [hr,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc]
  have hb : fogMass a ≤ cubeMass a := by unfold cubeMass fogMass; grind
  rw [Nat.mul_comm k 2] at hh
  exact Nat.mul_le_mul hh (Nat.pow_le_pow_left hb r)

theorem powered {s k : Nat} (ha : 1≤a)
    (big : (a+1)*(s+t)+a*((a+2)*(2*k)+1) ≤ (2*a+1)*t) :
    fogMass a^(s+t)*(2^k)^2 ≤ fixedMass a^s*cubeMass a^t := by
  have ht : s≤t := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_le_mul_left a (show t≤s by omega)
    grind
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨l,hl,hp⟩ := packets a s m (by grind)
  have hg : (a+2)*(2*k)≤l := by
    apply Nat.le_of_mul_le_mul_left _ ha
    grind
  have sw (x : Nat) : (x^2)^s=(x^s)^2 := by rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  rw [Nat.mul_pow,sw] at hp
  have := Nat.mul_le_mul (amplify ha hg) hp
  apply Nat.le_of_mul_le_mul_right _
    (show 0<fogMass a^l*cubeMass a^l from Nat.mul_pos (Nat.pow_pos (fog_pos a)) (Nat.pow_pos (cube_pos a)))
  simp only [Nat.pow_add]
  grind
end

/-! One smoothing parameter for a whole tail. -/

section
theorem cutoff {k u w : Nat} (hk : 1≤k) (hw : w≤u) (hg : 8*u*k<w^2) :
    ∃ a : Nat, 1≤a ∧ u + 2*a*((a+2)*(2*k)+1) ≤ (2*a+1)*w := by
  have h8 : 8*k < w := by
    apply Nat.lt_of_not_ge
    intro he
    have := Nat.mul_le_mul he hw
    grind
  have hq : 2≤w/(4*k) := (Nat.le_div_iff_mul_le (show 0<4*k by omega)).mpr (by omega)
  obtain ⟨a,he⟩ := Nat.exists_eq_add_of_le (show 1≤w/(4*k) by omega)
  have ha : 1≤a := by omega
  let l := w%(4*k)
  have hl : l<4*k := Nat.mod_lt _ (by omega)
  have hh : w=4*k*(a+1)+l := by
    have := Nat.div_add_mod w (4*k)
    rw [he] at this
    grind
  have hv : 1≤a*k := Nat.mul_pos ha hk
  have h1 : a*k≤(a*k)*(a*k) := Nat.le_mul_of_pos_left _ hv
  have h2 : l*l≤8*a*k*l := by
    have := Nat.le_mul_of_pos_left k ha
    exact Nat.mul_le_mul_right _ (by grind)
  refine ⟨a,ha,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0<8*k by omega)
  have hh' : w^2 + 8*k*(2*a*((a+2)*(2*k)+1)) ≤ 8*k*((2*a+1)*w) := by
    rw [hh]
    grind
  grind

theorem threshold {u w k : Nat}
    (hw : u + 2*a*((a+2)*(2*k)+1) ≤ (2*a+1)*w)
    (ht : u+w≤2*t) :
    (a+1)*u+a*((a+2)*(2*k)+1) ≤ (2*a+1)*t := by
  have := Nat.mul_le_mul_left (2*a+1) ht
  grind
end

/-! A square-root tail without a mark multiplicity cut. -/

section
def out (k : Nat) (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  if 8*J.length*k < (2*diameter L J v-J.length)^2 then 1 else 0

theorem bounded (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    diameter L J v ≤ J.length := by
  apply diameter_le.mpr
  intro b _ e _
  obtain ⟨s,he,_⟩ := gain_value 1 b e J
  omega

theorem panel_tail (P Q : Nat) {k : Nat} (hk : 1≤k) (hu : Uniform L I c J)
    (hj : J⊆I) (hn : J.Nodup) :
    2^k * panel P Q I c (out k L J) ≤ panel P Q I c (countAt L) := by
  obtain ⟨r,hr,hg⟩ := Redpoll.ceiling (8*J.length*k)
  have hit (v : Window d) (hv : 0<out k L J v) :
      J.length+(r+1) ≤ 2*diameter L J v ∧ out k L J v=1 := by
    unfold out at hv ⊢
    split at hv <;> rename_i h
    · have hh := (Nat.pow_lt_pow_iff_left (n:=2) (by decide)).mp (Nat.lt_of_le_of_lt hr h)
      exact ⟨by omega,ite_eq_left h⟩
    omega
  by_cases hw : r+1 ≤ J.length
  · obtain ⟨a,ha,hc⟩ := cutoff hk hw hg
    have paid (v : Window d) (hv : 0<2^k*out k L J v) :
        ∃ b∈L, Offered L a 1 J b v (2^k*out k L J v) := by
      obtain ⟨ht,hh⟩ := hit v (Nat.pos_of_mul_pos_left hv)
      obtain ⟨b,hb,e,he,ht'⟩ := farthest (show 0<diameter L J v by omega)
      obtain ⟨s,hj',hg'⟩ := gain_value a b e J
      refine ⟨b,(List.mem_filter.mp hb).1,of_decide_eq_true (List.mem_filter.mp hb).2,e,he,?_⟩
      have ht'' := threshold hc ht
      rw [ht',hj'] at ht''
      rw [hh,Nat.mul_one,hj',hg',Nat.one_pow,Nat.one_mul]
      exact powered ha ht''
    have he := maximum_bill P Q ha hu hj hn (show 0<1 by decide)
      (f:=fun v => 2^k*out k L J v) paid
    rwa [panel_mul,Nat.one_mul] at he
  · have he : out k L J=fun _ => 0 := by
      funext v
      apply Nat.eq_zero_of_not_pos
      intro hv
      have := (hit v hv).1
      have := bounded L J v
      omega
    simp [he,panel,census_const]
end

end Ternary.Vireo
