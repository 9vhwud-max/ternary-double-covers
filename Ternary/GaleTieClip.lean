import Ternary.GaleTieCut

/-! A binomial upper bound for the clipped deviation on each box. -/
namespace Ternary.GaleTie
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+3))}

private theorem square (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h;grind
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h;grind

private theorem clipped (s r y : Nat) (h : 4*d ≤ 10*s) :
    2*y*(4*d-r)+2*(10*s)*r ≤ y*y+(10*s)*(10*s)+r*r := by
  by_cases u : r ≤ 4*d
  · obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le u
    have g := Nat.mul_le_mul_left (2*y) h
    have f := square (y+r) (10*s)
    have k : 4*d-r=m := by omega
    rw [k]
    have := congrArg (fun x => y*x) e
    grind
  rw [show 4*d-r=0 by omega]
  have := square (10*s) r
  grind

private theorem clippedWalk (s y n t : Nat) (h : 4*d ≤ 10*s) :
    2*y*costWeight n (fun j => 4*d-20*j) t + 2*(10*s)*(20*t+10*n)*2^n ≤
      (100*n+y*y+(10*s)*(10*s)+(20*t+10*n)*(20*t+10*n))*2^n := by
  induction n generalizing t with
  | zero => simpa [costWeight] using clipped s (20*t) y h
  | succ n ih =>
    rw [costWeight,Nat.pow_succ]
    have := Nat.add_le_add (ih (t+1)) (ih t)
    grind

private theorem walkAxis (b : Box (d+1)) (x : Window d) (F : Nat → Nat) (t : Nat) :
    let W := fun u => F (stars (d:=d+1) (u,x)+t)*oddHit (d:=d+1) (u,x) b
    1*W none + 1*(W (some 0)+W (some 1)+W (some 2)) =
      F (stars x+(t+(1-isPair b.1))) * oddHit x b.2 + F (stars x+t) * oddHit x b.2 := by
  dsimp only
  have e : 2*vol x b.2 % 2 = 0 := by omega
  cases s : b.1 with
  | one a | omitOne a =>
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by clear s;revert a;decide
    rcases ha with h|h|h <;> rw [h] <;>
      simp [stars,oddHit,vol,overlap,s,h,Side.hit,isPair,e,Nat.add_assoc,Nat.add_comm 1 t]

private theorem walk (b : Box d) (F : Nat → Nat) (t : Nat) :
    census 1 1 (fun x => F (stars x+t)*oddHit x b) =
      2^pairs b * costWeight (d-pairs b) F t := by
  induction d generalizing t with
  | zero => simp [census,pairs,stars,costWeight,oddHit,vol]
  | succ n ih =>
    rw [census,funext (fun x => walkAxis b x F t),census_add,ih,ih]
    have k := pairs_le b.2
    cases s : b.1 with
    | one a =>
      simp only [isPair,pairs,s,show n+1-pairs b.2=n-pairs b.2+1 by omega,costWeight,Nat.mul_add]
    | omitOne a =>
      simp only [isPair,pairs,s,Nat.succ_sub_succ_eq_sub,Nat.pow_succ];grind

theorem clippedBox (b : Box (d+3)) (y : Nat) :
    2*y*census 1 1 (fun x => (4*d-20*stars x)*oddHit x (tail b)) ≤
      (100*d+y*y)*2^d + 8*y*d*2^d*small b := by
  by_cases u : 3*d < 5*pairs (tail b)
  · rw [small,ite_eq_left u,Nat.mul_one]
    have f := census_mono 1 1 (fun x => Nat.mul_le_mul_right (oddHit x (tail b))
      (show 4*d-20*stars x ≤ 4*d by omega))
    rw [census_mul,odd_count] at f
    have := Nat.mul_le_mul_left (2*y) f
    grind
  rw [small,ite_eq_right u,Nat.mul_zero,Nat.add_zero]
  have t := walk (tail b) (fun j => 4*d-20*j) 0
  simp only [Nat.add_zero] at t
  rw [t]
  have p := pairs_le (tail b)
  have g := clippedWalk (d-pairs (tail b)) y (d-pairs (tail b)) 0 (d:=d) (by omega)
  have z := Nat.mul_le_mul_left (2^pairs (tail b)) g
  have a := Nat.mul_le_mul_right (2^d) (show 100*(d-pairs (tail b)) ≤ 100*d by omega)
  have r : 2^d = 2^pairs (tail b) * 2^(d-pairs (tail b)) := by
    rw [←Nat.pow_add,Nat.add_sub_of_le p]
  rw [r] at a ⊢
  grind

private theorem clipList (L : List (Box (d+3))) (y : Nat) :
    2*y*census 1 1 (fun x => (4*d-20*stars x)*data x L) ≤
      (100*d+y*y)*(2^d*L.length) + 8*y*d*2^d*rare L := by
  induction L with
  | nil => simp [data,marked,census_const,rare]
  | cons b L ih =>
    have e (x : Window d) : data x (b::L) = oddHit x (tail b) + data x L := by
      simp only [data,marked,total_cons];rfl
    have f : rare (b::L) = small b + rare L := total_cons _ _ _
    simp only [e,Nat.mul_add,census_add,f,List.length_cons]
    have := clippedBox b y
    grind

theorem truncate (A M : List (Box (d+3))) (y : Nat) :
    2*y*census 1 1 (fun x => (4*d-20*stars x)*qty A M x) ≤
      (100*d+y*y)*(2^d*(A.length+M.length)) + 8*y*d*2^d*(rare A + rare M) := by
  have := Nat.add_le_add (clipList A y) (clipList M y)
  simp only [qty,data,Nat.mul_add,census_add] at *
  omega

end Ternary.GaleTie
