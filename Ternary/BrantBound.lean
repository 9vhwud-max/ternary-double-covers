import Ternary.BrantMoment

namespace Ternary.Brant
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover
open Heron Pine
open Auk

/-! Two colours require many matches, temporarily allowing repeated axes. -/

section
noncomputable def bin (L : List (Box d)) (v : Window d) (k : Fin d) (a : Bool) (i : Fin d) :=
  if colour L v i k=a then tick L v i else 0

noncomputable def both (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  tick L v k * (if colour L v i k=colour L v j k then tick L v i*tick L v j else 0)

theorem bins (L : List (Box d)) (v : Window d) (k : Fin d) :
    degree L v = sumI (bin L v k false) + sumI (bin L v k true) := by
  rw [degree,←sumI_add]
  apply axis_eq
  intro i
  unfold bin; cases colour L v i k <;> simp

theorem pairs_in_bins (L : List (Box d)) (v : Window d) (k : Fin d) :
    sumI (fun i => sumI (fun j => both L v i j k)) =
      tick L v k*((sumI (bin L v k false))^2+(sumI (bin L v k true))^2) := by
  have he (i j : Fin d) : both L v i j k = tick L v k *
      (bin L v k false i*bin L v k false j+bin L v k true i*bin L v k true j) := by
    unfold bin both
    cases colour L v i k <;> cases colour L v j k <;> simp
  simp only [he,sumI_mul,sumI_add,axis_mul,Nat.pow_two]

theorem match_all (L : List (Box d)) (v : Window d) :
    (degree L v)^3 ≤ 2*triples (both L v) := by
  have he (k : Fin d) :
      tick L v k*(degree L v)^2 ≤ 2*sumI (fun i => sumI (fun j => both L v i j k)) := by
    rw [pairs_in_bins,bins L v k]
    have hh := sq_amgm (sumI (bin L v k false)) (sumI (bin L v k true))
    have ht := Nat.mul_le_mul_left (tick L v k) hh
    grind
  have hm := sumI_mono he
  rw [axis_mul,sumI_mul] at hm
  rw [←roll (both L v),Nat.pow_succ,Nat.mul_comm ((degree L v)^2)]
  exact hm
end

/-! Remove repetitions, charging only marked windows. -/

section
def repeatFee (i j k : Fin d) : Nat :=
  (if j=i then 1 else 0)+(if k=i then 1 else 0)+(if k=j then 1 else 0)

theorem repeat_total (d : Nat) : triples (repeatFee (d:=d))=3*d^2 := by
  have he : triples (d:=d) (fun _ j k => if k=j then 1 else 0)=d^2 := by
    simp only [triples,sumI_delta,axes_const]; grind
  have hj : triples (d:=d) (fun i _ k => if k=i then 1 else 0)=d^2 := by
    exact (swap_front (d:=d) (fun _ j k => if k=j then 1 else 0)).trans he
  have hk : triples (d:=d) (fun i j _ => if j=i then 1 else 0)=d^2 := by
    exact (swap_back (d:=d) (fun i _ k => if k=i then 1 else 0)).trans hj
  unfold repeatFee
  rw [triple_add,triple_add,he,hj,hk]; omega

theorem debit (h : Double L) (v : Window d) (i j k : Fin d) :
    both L v i j k ≤ good L i j k v + countAt L v*repeatFee i j k := by
  unfold both
  split
  · next e =>
    by_cases a : tick L v i=1
    · by_cases b : tick L v j=1
      · by_cases c : tick L v k=1
        · rw [a,b,c,Nat.one_mul,Nat.one_mul]
          have ht := nonempty h a
          have hw : countAt L v*repeatFee i j k=0 ∨ 1 ≤ countAt L v*repeatFee i j k := by omega
          rcases hw with t|t
          · have hr : repeatFee i j k=0 := (Nat.mul_eq_zero.mp t).resolve_left (by omega)
            have hn : i≠j ∧ i≠k ∧ j≠k := by
              refine ⟨?_,?_,?_⟩ <;> intro he <;> unfold repeatFee at hr <;>
                simp only [he,ite_true] at hr <;> omega
            have hm : Match L v i j k := ⟨hn.1,hn.2.1,hn.2.2,a,b,c,e⟩
            rw [good,yes hm]; omega
          omega
        have := tick_le L v k
        rw [show tick L v k=0 by omega,Nat.zero_mul]
        exact Nat.zero_le _
      have := tick_le L v j
      rw [show tick L v j=0 by omega,Nat.mul_zero,Nat.mul_zero]
      exact Nat.zero_le _
    have := tick_le L v i
    rw [show tick L v i=0 by omega,Nat.zero_mul,Nat.mul_zero]
    exact Nat.zero_le _
  rw [Nat.mul_zero]
  exact Nat.zero_le _

theorem local_triples (h : Double L) (v : Window d) :
    (degree L v)^3 ≤ 2*triples (fun i j k => good L i j k v) + (6*d^2)*countAt L v := by
  have he := triple_mono (debit h v)
  rw [triple_add,triple_mul,repeat_total] at he
  have ht := match_all L v
  grind
end

/-! Cubic demand in terms of heavy windows and the total number of witnesses. -/

section
theorem tally_add (f g : Weight d) :
    tally (fun v => f v + g v)=tally f + tally g := census_add 1 1 f g

theorem tally_mul (a : Nat) (f : Weight d) :
    tally (fun v => a*f v)=a*tally f := census_mul 1 1 a f

theorem tally_triples (L : List (Box d)) :
    tally (fun v => triples (fun i j k => good L i j k v)) = triples (score L) := by
  simp only [triples,score,tally_axes]

noncomputable def third (L : List (Box d)) := tally (fun v => (degree L v)^3)

theorem global_triples (h : Double L) :
    third L ≤ 42*d^2*mass L + 128*d^3*haze L + 16*triples (loadAt L) := by
  have e : third L ≤ tally (fun v =>
      2*triples (fun i j k => good L i j k v) + (6*d^2)*countAt L v) :=
    census_mono 1 1 (local_triples h)
  rw [tally_add,tally_mul,tally_mul,tally_triples] at e
  have := first_cost h
  unfold mass at *
  grind

theorem cubic_charge (h : Double L) :
    4*(tally (degree L))^3 ≤ (mass L)^2*
      (42*d^2*mass L + 128*d^3*haze L + 16*triples (loadAt L)) := by
  have e : 4*(tally (degree L))^3 ≤ (mass L)^2*third L :=
    (sites d).cubic (degree L) (countAt L) (supported h)
  exact Nat.le_trans e (Nat.mul_le_mul_left _ (global_triples h))
end

/-! Price the two types of exceptions at different powers of dimension. -/

section
theorem square_three (a b c : Nat) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  have := sq_amgm a b
  have := sq_amgm a c
  have := sq_amgm b c
  grind

theorem prices {d M H R : Nat} (hd : 1≤d) (hh : 4*H ≤ M)
    (hr : R^2 ≤ d^2*M*(145*d^3*M+64*d^4*H)) :
    (42*d^2*M+128*d^3*H+16*R)^2 ≤
      2025*(64*d^5*M^2 + 32*d^6*M*H) := by
  have h1 : (42*d^2*M)^2 ≤ 1764*(d^5*M^2) := by
    have := Nat.mul_le_mul_left (1764*(d^4*M^2)) hd
    grind
  have h2 : (128*d^3*H)^2 ≤ 4096*(d^6*M*H) := by
    have := Nat.mul_le_mul_left (4096*d^6*H) hh
    grind
  have h3 : (16*R)^2 ≤ 37120*(d^5*M^2)+16384*(d^6*M*H) := by
    have := Nat.mul_le_mul_left 256 hr
    grind
  have h4 := square_three (42*d^2*M) (128*d^3*H) (16*R)
  have h5 : 2025*(64*d^5*M^2 + 32*d^6*M*H)=
      129600*(d^5*M^2)+64800*(d^6*M*H) := by grind
  rw [h5]; omega

theorem high_charge {W M K C : Nat} (he : 6*W≤3*M+2*K)
    (hm : 2*M < W) (hk : 4*K^3 ≤ M^2*C) : 45*W^3 ≤ M^2*C := by
  have h1 : 9*W ≤ 4*K := by omega
  have h2 := Nat.pow_le_pow_left h1 3
  rw [Nat.mul_pow,Nat.mul_pow] at h2
  omega

theorem clearing {d W M K H R : Nat} (hd : 1≤d) (he : 6*W ≤ 3*M+2*K)
    (hh : 4*H≤M) (hr : R^2 ≤ d^2*M*(145*d^3*M+64*d^4*H))
    (hk : 4*K^3 ≤ M^2*(42*d^2*M+128*d^3*H+16*R)) :
    W^6 ≤ 64*d^5*M^6 + 32*d^6*M^5*H := by
  by_cases hm : W ≤ 2*M
  · have hu : 1 ≤ d^5 := Nat.pow_pos hd
    have hp := Nat.pow_le_pow_left hm 6
    have := Nat.mul_le_mul_left (64*M^6) hu
    grind
  have h1 := Nat.pow_le_pow_left (high_charge he (by omega) hk) 2
  rw [Nat.mul_pow,Nat.mul_pow] at h1
  have h2 := Nat.mul_le_mul_left ((M^2)^2) (prices hd hh hr)
  have h3 := Nat.le_trans h1 h2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2025 by decide)
  grind
end

/-! The global polynomial tradeoff and consequences for sparse and dense regimes. -/

section
/-- A sixth-power tradeoff valid without any structural hypothesis. -/
theorem balance (h : Double L) (hd : 1≤d) :
    (4^d)^6 ≤ 64*d^5*(2^d*L.length)^6 + 32*d^6*(2^d*L.length)^5*storms L := by
  have e := clearing hd (requests_total h) (four_haze L) (tickets_bound h) (cubic_charge h)
  have he : mass L=2^d*L.length := pure_count L
  rw [he] at e
  exact e

/-- Polynomial improvement with an arbitrary integer budget on heavy windows. -/
theorem budget (h : Double L) (hd : 1≤d) {a : Nat} (ha : d*storms L ≤ a*(2^d*L.length)) :
    (2^d)^6 ≤ (64+32*a)*d^5*L.length^6 := by
  have he := balance h hd
  have hp := Nat.mul_le_mul_left (32*d^5*(2^d*L.length)^5) ha
  have h4 : 4^d=2^d*2^d := by rw [←Nat.mul_pow]
  rw [h4,Nat.mul_pow] at he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2^d)^6 by exact Nat.pow_pos (Nat.pow_pos (by decide)))
  grind

theorem sparse (h : Double L) (hd : 1≤d) (ha : d*storms L ≤ 2*(2^d*L.length)) :
    (2^d)^6 ≤ 128*d^5*L.length^6 := budget h hd ha

theorem light (h : Double L) (hd : 1≤d) (ha : storms L=0) :
    (2^d)^6 ≤ 64*d^5*L.length^6 :=
  budget h hd (a:=0) (by simp [ha])

/-- A bounded coefficient of 2^d/d forces a positive heavy fraction of the mass. -/
theorem dense (h : Double L) (hd : 1≤d) {a : Nat}
    (ha : d*L.length≤a*2^d) (hl : 128*a^6≤d) :
    2^d*L.length ≤ 64*a^6*storms L := by
  let M := 2^d*L.length
  let W := 4^d
  have hc : d*M ≤ a*W := by
    have e := Nat.mul_le_mul_left (2^d) ha
    have h4 : W=2^d*2^d := by unfold W; rw [←Nat.mul_pow]
    unfold M; rw [h4]; grind
  have hb : W^6 ≤ 64*d^5*M^6 + 32*d^6*M^5*storms L := balance h hd
  by_cases e : M=0
  · change M ≤ _; rw [e]; exact Nat.zero_le _
  have hm : 0<M := by omega
  have h1 := Nat.pow_le_pow_left hc 6
  rw [Nat.mul_pow,Nat.mul_pow] at h1
  have h2 := Nat.mul_le_mul_left (a^6) hb
  have h3 := Nat.mul_le_mul_right (d^5*M^6) hl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d^6*M^5 from
    Nat.mul_pos (Nat.pow_pos hd) (Nat.pow_pos hm))
  change d^6*M^5*M ≤ _
  grind
end

end Ternary.Brant
