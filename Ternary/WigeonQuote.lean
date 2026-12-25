import Ternary.WigeonPrice

/-! Price certificates, rounded bounds on section sums, and their reuse as prices. -/
namespace Ternary.Wigeon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
variable {d : Nat}

def tariff (a b c t e k : Nat) :=
  a*(if k=0 then 1 else 0)+b*(if k=1 then 1 else 0)+c*(if k=2 then 1 else 0)+
    t*(if k=3 then 1 else 0)+e*(if k=4 then 1 else 0)

def short (a b c t e m : Nat)
    (f : ∀ L : List (Box d), Double L → m≤a*C L 0+b*C L 1+c*C L 2+t*C L 3+e*C L 4) :
    Quote d :=
  ⟨tariff a b c t e,m,fun L h => by
    simp only [tariff,total_plus,total_scale]
    exact f L h⟩

def line (d : Nat) : Quote d :=
  short 3 2 0 0 0 6 fun _ h => by have := Hazel.base_price h; omega

def pair (d : Nat) (hd : 4≤d) : Quote d :=
  short (3*d) (2*d+4) 6 0 0 (18*d) fun _ h => by have := Hazel.pair_price hd h; omega

def even (d : Nat) (hd : 6≤d) (he : d%2=0) : Quote d :=
  short (3*d) (2*d+2) 6 0 0 (18*d) fun _ h => by have := Avocet.even_price hd he h; omega

def W (L : List (Box d)) := total L (fun b => d+pairs b)

theorem sections {m : Nat} (lo : ∀ B : List (Box d), Double B → m≤B.length)
    {L : List (Box (d+1))} (h : Double L) : 3*(d+1)*m≤W L := by
  have v := (Quote.start lo 1).lift.valid L h
  have u (b : Box (d+1)) :
      Yarrow.step (d+1) (fun _ => 1) (pairs b)=d+1+pairs b := by
    have := pairs_le b
    simp only [Yarrow.step,Nat.mul_one]; omega
  change 3*(d+1)*(1*m) ≤ total L (fun b => Yarrow.step (d+1) (fun _ => 1) (pairs b)) at v
  simpa only [u,Nat.one_mul,W] using v

def Depth (d n : Nat) :=
  ∀ L : List (Box d), Double L → W L+n ≤ (2*d-2)*L.length

theorem round_down (q : Quote d) (c v n : Nat)
    (u : ∀ i : Fin (d+1), q.fee i.val+c*(d+i.val)≤c*(2*d-2)+v*2^i.val)
    (l : c*(n-1)+v*(2*3^d)<q.rhs) : Depth d n := by
  intro L h
  have t := total_le L (fun x => q.fee (pairs x)+c*(d+pairs x))
    (fun x => c*(2*d-2)+v*2^pairs x)
    (fun x _ => u ⟨pairs x,Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_plus,total_plus,total_const,total_scale,total_scale,volume h,Nat.mul_assoc c] at t
  have s := q.valid L h
  apply Nat.le_of_not_lt; intro y
  have a : c*((2*d-2)*L.length)≤c*(total L (fun x => d+pairs x)+(n-1)) := by
    apply Nat.mul_le_mul_left; unfold W at y; omega
  rw [Nat.mul_add] at a; omega

def curve (d k : Nat) := 2^k+2^(d-1)*(2*d-2)-2^(d-1)*(d+k)

def from_depth {n : Nat} (p : Depth d n) : Quote d :=
  ⟨curve d,2*3^d+2^(d-1)*n,fun L h => by
    let c := 2^(d-1)
    have t := total_le L (fun b => 2^pairs b+c*(2*d-2))
      (fun b => curve d (pairs b)+c*(d+pairs b))
      (fun b _ => by unfold curve c; omega)
    rw [total_plus,volume h,total_const,Nat.mul_assoc,total_plus,total_scale] at t
    have e := Nat.mul_le_mul_left c (p L h)
    rw [Nat.mul_add,W] at e
    change 2*3^d+c*n≤_
    omega⟩

end Ternary.Wigeon
