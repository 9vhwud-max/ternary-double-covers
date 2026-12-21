import Ternary.PrismTightFinal
namespace Ternary.Active.Refine.Foot.Offset.SurgeT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

def Block : Nat → Type
  | 0 => Bool
  | n+1 => Block n × Block n

def join : {n : Nat} → Block n → Block n → Block n
  | 0, x, y => Bool.xor x y
  | n+1, x, y => (join (n:=n) x.1 y.1, join (n:=n) x.2 y.2)

def wt : {n : Nat} → Block n → Nat
  | 0, x => Bool.toNat x
  | n+1, x => wt (n:=n) x.1 + wt (n:=n) x.2 + wt (join (n:=n) x.1 x.2)

private theorem swap {n : Nat} (x y : Block n) : join x y = join y x := by
  induction n with
  | zero => exact Bool.xor_comm x y
  | succ n ih => rw [join,join,ih x.1 y.1,ih x.2 y.2]

private theorem cancel {n : Nat} (x y : Block n) : join x (join x y) = y := by
  induction n with
  | zero =>
    change Bool.xor (x : Bool) (Bool.xor x y) = (y : Bool)
    exact (by decide +kernel : ∀ x y : Bool, Bool.xor x (Bool.xor x y) = y) x y
  | succ n ih =>
    rw [join,join]
    exact Prod.ext (ih x.1 y.1) (ih x.2 y.2)

private theorem classify (x : Block 3) :
    wt x ≤ 18 ∧ wt x % 2 = 0 := by
  have a : ∀ b c d e f g h i : Bool,
      let v : Block 3 := (((b,c),(d,e)),((f,g),(h,i)))
      wt v ≤ 18 ∧ wt v % 2 = 0 := by decide +kernel
  exact a x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2

set_option maxHeartbeats 2000000 in
private theorem latin (x y : Block 3) :
    wt x = 18 → wt y = 18 → wt (join x y) ≠ 16 := by
  have a : ∀ b c d e f g h i : Bool,
      let v : Block 3 := (((b,c),(d,e)),((f,g),(h,i)))
      wt v = 18 → ∀ j k l m p q r s : Bool,
      let u : Block 3 := (((j,k),(l,m)),((p,q),(r,s)))
      wt u = 18 → wt (join v u) ≠ 16 := by decide +kernel
  intro h
  exact a x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 h
    y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2

theorem no52 (x : Block 4) : wt x ≠ 52 := by
  rw [wt]
  have a := classify x.1
  have b := classify x.2
  have c := classify (join x.1 x.2)
  have p := latin x.1 x.2
  have q := latin x.1 (join x.1 x.2)
  rw [cancel] at q
  have r := latin x.2 (join x.2 x.1)
  rw [cancel,swap x.2 x.1] at r
  omega

end Ternary.Active.Refine.Foot.Offset.SurgeT
