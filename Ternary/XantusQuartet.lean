import Ternary.XantusGap

namespace Ternary.Xantus
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Skua Dotterel Hoatzin
variable {d a z t : Nat} {L R : List (Box d)} {b e : Box d}
  {I J : List (Fin d)} {c v : Window d} {i j : Fin d} {x y : Ink}

/-! One lower bound for the sum of squared gaps. -/

section
def variation (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  total J (fun i => gap L v i^2)

def drift (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  2*Vireo.diameter L J v-J.length

theorem decomposition (h : Cell L J v) :
    total J (crossed (units L v))+2*variation L J v = 2*halfAt L v^2*J.length := by
  have ht := equal_on J (fun _ hi => difference h hi)
  rw [total_plus,total_scale,total_const] at ht
  exact ht

theorem charge {p m u w r : Nat}
    (hc : m+2*r=2*p^2*u) (ht : m+t*(2*p)≤t*(2*p)^2) (hw : 2*t≤u+w) :
    u*p≤2*r+p*(2*p-1)*w := by
  by_cases hz : p=0
  · simp [hz]
  have he : 2*p-1+1=2*p := by omega
  have hp : p*(2*p-1)+p=2*p^2 := by
    have := congrArg (fun q => p*q) he
    grind
  have hu := congrArg (fun q => u*q) hp
  have hv := congrArg (fun q => 2*t*q) hp
  have := Nat.mul_le_mul_left (p*(2*p-1)) hw
  grind

/-- The only excess term depends on a single diameter, for all pairs at once. -/
theorem forced (h : Cell L J v) :
    J.length*halfAt L v ≤ 2*variation L J v+
      halfAt L v*(2*halfAt L v-1)*drift L J v := by
  have ht := joint L J v
  rw [twice h.exactCover] at ht
  exact charge (decomposition h) ht (by unfold drift; omega)

def shortfall (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  J.length*halfAt L v - 2*variation L J v

def scarce (k : Nat) (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  if 8*J.length*k*(halfAt L v*(2*halfAt L v-1))^2 < shortfall L J v^2 then 1 else 0

theorem inclusion (h : Cell L J v) (k : Nat) :
    scarce k L J v ≤ Vireo.out k L J v := by
  have he : shortfall L J v≤halfAt L v*(2*halfAt L v-1)*drift L J v := by
    have := forced h
    unfold shortfall; omega
  unfold Vireo.out
  split
  · unfold scarce; split <;> omega
  rename_i hn
  have hd : drift L J v^2≤8*J.length*k := Nat.le_of_not_gt hn
  have hq := Nat.pow_le_pow_left he 2
  rw [Nat.mul_pow] at hq
  have hx := Nat.mul_le_mul_left ((halfAt L v*(2*halfAt L v-1))^2) hd
  rw [Nat.mul_comm _ (8*J.length*k)] at hx
  simp [scarce,Nat.not_lt_of_ge (Nat.le_trans hq hx)]
end

/-! Extra restrictions at four marks, and the light case. -/

section
def balanced (L : List (Box d)) (v : Window d) (i : Fin d) :=
  if gap L v i=0 then 1 else 0

theorem alternatives (h : Cell L J v) (hi : i∈J) :
    gap L v i ≤ halfAt L v ∧ (gap L v i+halfAt L v)%2=live L v i := by
  obtain ⟨x,hx⟩ := h.letter i hi
  obtain ⟨hy,hw,hyw⟩ := turn x
  obtain ⟨m,n,he,hy,hw,_⟩ := at_letter h hi hx hy hw hyw
  rw [h.parity hi]
  simp only [gap,hx,Option.getD,swing]
  omega

theorem four (h : Cell L J v) (hi : i∈J) (hp : halfAt L v=2) :
    gap L v i^2 + (3*live L v i+4*balanced L v i)=4 := by
  obtain ⟨he,hh⟩ := alternatives h hi
  have ht : gap L v i=0 ∨ gap L v i=1 ∨ gap L v i=2 := by omega
  rcases ht with hg|hg|hg <;> simp [balanced,hg,hp] at hh ⊢ <;> omega

theorem quartet (h : Cell L J v) (hp : countAt L v=4) :
    3*degreeAt L J v+4*total J (balanced L v) ≤ 6*Vireo.diameter L J v := by
  have he : halfAt L v=2 := by rw [twice h.exactCover] at hp; omega
  have hg := equal_on J (fun _ hi => four h hi he)
  rw [total_plus,total_plus,total_scale,total_scale,total_const] at hg
  have ht := joint L J v
  have hx := decomposition h
  rw [hp] at ht
  rw [he] at hx
  unfold degreeAt
  unfold variation at hx
  omega

theorem reserve (h : Cell L J v) (hp : countAt L v=4) :
    4*total J (balanced L v) ≤ 3*total J (off L v)+3*drift L J v := by
  have := quartet h hp
  have := degree_sum L J v
  unfold drift
  omega

theorem light (h : Cell L J v) (hp : countAt L v=2) :
    degreeAt L J v ≤ Vireo.diameter L J v := by
  have he : halfAt L v=1 := by rw [twice h.exactCover] at hp; omega
  have hb (i : Fin d) (hi : i∈J) :
      gap L v i^2 + live L v i=1 := by
    obtain ⟨hx,ha⟩ := alternatives h hi
    have ht : gap L v i=0 ∨ gap L v i=1 := by omega
    rcases ht with hg|hg <;> simp [hg,he] at ha ⊢ <;> omega
  have hg := equal_on J hb
  rw [total_plus,total_const] at hg
  have ht := joint L J v
  have hx := decomposition h
  rw [hp] at ht
  rw [he] at hx
  unfold degreeAt
  unfold variation at hx
  omega
end

end Ternary.Xantus
