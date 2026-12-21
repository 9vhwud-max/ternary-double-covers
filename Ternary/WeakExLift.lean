import Ternary.WeakExFace
import Ternary.Lift

namespace Ternary.Active.Refine.Foot.Offset.WeakEx
open Chart Lower Cascade SupportCode OuterPay Cycle
attribute [local instance] Mixed.eachCut
variable {d : Nat} {L : List (Box d)} {i j : Fin 4} {x : Window 4}

open Lift
variable {r : Nat} {α : Type} {y : Window d}

def pre (a : Word α 4) (t : Word α d) : Word α (d+4) :=
  (a.1,a.2.1,a.2.2.1,a.2.2.2.1,t)
def hd (i : Fin 4) : Fin (d+4) := ⟨i.val,by omega⟩
def tl (j : Fin d) : Fin (d+4) := j.succ.succ.succ.succ

theorem hd_put (x : Window 4) (y : Window d) (i : Fin 4) (v : Cut) :
    put (pre x y) (hd i) v = pre (put x i v) y := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> rfl

theorem tl_put (x : Window 4) (y : Window d) (j : Fin d) (v : Cut) :
    put (pre x y) (tl j) v = pre x (put y j v) := rfl

theorem split (i : Fin (d+4)) : (∃ j, i = hd j) ∨ ∃ j, i = tl j := by
  by_cases p : i.val < 4
  · exact .inl ⟨⟨i.val,p⟩,rfl⟩
  exact .inr ⟨⟨i.val-4,by omega⟩,Fin.ext (by simp [tl]; omega)⟩

theorem split_win (z : Window (d+4)) : ∃ x y, z = pre (d:=d) (α:=Cut) x y :=
  ⟨(z.1,z.2.1,z.2.2.1,z.2.2.2.1,()),z.2.2.2.2,rfl⟩

theorem split_sum (f : Fin (d+4) → Nat) :
    sumI f = sumI (fun i => f (hd i)) + sumI (fun j => f (tl j)) := by
  change f 0 + (f 1 + (f 2 + (f 3 + sumI (fun j => f (tl j))))) =
    (f 0 + (f 1 + (f 2 + (f 3 + 0)))) + _
  omega

private theorem times (B : List (Box 4)) (L : List (Box d))
    (f : Box (d+4) → Nat) (g : Box 4 → Nat) (u : Box d → Nat)
    (e : ∀ b c, f (pre b c) = g b * u c) :
    total (tensor B L) f = total B g * total L u := by
  induction B with
  | nil => simp [tensor]
  | cons b bs ih =>
    have a : attach L b = L.map (fun c => pre b c) := by
      simp only [attach,front]; erw [List.map_map,List.map_map,List.map_map]; rfl
    have t : total (tensor (b::bs) L) f =
        total L (fun c => g b * u c) + total (tensor bs L) f := by
      unfold tensor total
      rw [List.flatMap_cons,a,List.map_append,List.sum_append,List.map_map]
      simp only [Function.comp_def,e]
    rw [t,ih,total_scale,total_cons,Nat.add_mul]

private theorem products (B : List (Box 4)) (L : List (Box d))
    (x : Window 4) (y : Window d) (i : Fin 4) :
    count (tensor B L) (pre x y) = count B x * count L y ∧
    field (tensor B L) (hd i) (pre x y) = field B i x * total L (vol y) ∧
    ∀ j, field (tensor B L) (tl j) (pre x y) = total B (vol x) * field L j y := by
  refine ⟨?_,?_,?_⟩
  · apply times; intro b c
    have a : vol (pre x y) (pre b c) = vol x b * vol y c := by
      simp [vol,pre,Nat.mul_assoc]
    unfold oddHit; rw [a,Nat.mul_mod]
    have q (a b : Nat) : (a%2 * (b%2))%2 = a%2 * (b%2) := by
      rcases (show a%2=0 ∨ a%2=1 by omega) with h|h <;> rw [h] <;> simp
    exact q _ _
  · apply times; intro b c
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · change (isPair b.1 * (overlap x.2.1 b.2.1 * (overlap x.2.2.1 b.2.2.1 * (overlap x.2.2.2.1 b.2.2.2.1 * vol y c)))) = (isPair b.1 * (overlap x.2.1 b.2.1 * (overlap x.2.2.1 b.2.2.1 * (overlap x.2.2.2.1 b.2.2.2.1 * 1)))) * vol y c
      simp [Nat.mul_assoc]
    · change (overlap x.1 b.1 * (isPair b.2.1 * (overlap x.2.2.1 b.2.2.1 * (overlap x.2.2.2.1 b.2.2.2.1 * vol y c)))) = (overlap x.1 b.1 * (isPair b.2.1 * (overlap x.2.2.1 b.2.2.1 * (overlap x.2.2.2.1 b.2.2.2.1 * 1)))) * vol y c
      simp [Nat.mul_assoc]
    · change (overlap x.1 b.1 * (overlap x.2.1 b.2.1 * (isPair b.2.2.1 * (overlap x.2.2.2.1 b.2.2.2.1 * vol y c)))) = (overlap x.1 b.1 * (overlap x.2.1 b.2.1 * (isPair b.2.2.1 * (overlap x.2.2.2.1 b.2.2.2.1 * 1)))) * vol y c
      simp [Nat.mul_assoc]
    · change (overlap x.1 b.1 * (overlap x.2.1 b.2.1 * (overlap x.2.2.1 b.2.2.1 * (isPair b.2.2.2.1 * vol y c)))) = (overlap x.1 b.1 * (overlap x.2.1 b.2.1 * (overlap x.2.2.1 b.2.2.1 * (isPair b.2.2.2.1 * 1)))) * vol y c
      simp [Nat.mul_assoc]
  · intro j; apply times; intro b c
    simp [tl,pre,markAt,vol,Nat.mul_assoc]

private theorem partition_count (y : Window d) : count (partition d) y = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have q : count (partition (n+1)) y = total (partition n)
        (fun b => oddHit y (.one 2,b) + oddHit y (.omitOne 2,b)) := by
      rw [total_plus];unfold count total
      simp only [Lift.partition,front,List.map_append,List.sum_append]; erw [List.map_map,List.map_map]; rfl
    rw [q]; apply Eq.trans _ (ih y.2); unfold count;apply congrArg (total _);funext b
    have g : y.1 = none ∨ y.1 = some 0 ∨ y.1 = some 1 ∨ y.1 = some 2 := by
      cases y.1 <;> simp <;> omega
    rcases g with t|t|t|t <;> simp [oddHit,vol,t,overlap,Side.hit] <;> omega

private theorem parity (L : List (Box d)) (y : Window d) :
    total L (vol y) % 2 = count L y % 2 := by
  unfold count
  induction L with
  | nil => rfl
  | cons b t ih => rw [total_cons,total_cons]; unfold oddHit at *; omega

theorem mass (L : List (Box d)) (x : Window 4) (y : Window d) :
    count (build 4 L) (pre x y) = pop x + copies x * count L y := by
  have a : count (build 4 L) (pre x y) =
      count (tensor (wide 4) (partition d)) (pre x y) +
      count (tensor (masks 4) L) (pre x y) := by simp [build,count,total]
  rw [a,(products _ _ _ _ 0).1,(products _ _ _ _ 0).1,
    (matrix x).1,(matrix x).2,partition_count,Nat.mul_one]

theorem front_field (cov : Double L) (x : Window 4) (y : Window d) (i : Fin 4) :
    field (build 4 L) (hd i) (pre x y) % 2 = flag i x := by
  have a (j) : field (build 4 L) j (pre x y) =
      field (tensor (wide 4) (partition d)) j (pre x y) +
      field (tensor (masks 4) L) j (pre x y) := by simp [build,field,total]
  have v : count L y % 4 + 2*carry L y = 2 := carry_formula cov y
  rw [a,(products _ _ _ _ i).2.1,(products _ _ _ _ i).2.1,
    Nat.add_mod,Nat.mul_mod,Nat.mul_mod (field (masks 4) i x),
    parity,parity,partition_count,show count L y %2 =0 by omega]
  simp [flags];have := flags i x;omega

theorem back_field (L : List (Box d)) (x : Window 4) (y : Window d) (j : Fin d) :
    field (build 4 L) (tl j) (pre x y) % 2 = copies x %2 * (field L j y % 2) := by
  have a (j) : field (build 4 L) j (pre x y) =
      field (tensor (wide 4) (partition d)) j (pre x y) +
      field (tensor (masks 4) L) j (pre x y) := by simp [build,field,total]
  rw [a,(products _ _ _ _ 0).2.2,(products _ _ _ _ 0).2.2,
    Nat.add_mod,Nat.mul_mod,Nat.mul_mod (total (masks 4) (vol x)),
    parity,parity,(matrix x).1,(matrix x).2,show pop x %2 =0 by unfold pop;omega]
  rcases (show copies x %2 = 0 ∨ copies x %2=1 by omega) with h|h <;> simp [h]

end Ternary.Active.Refine.Foot.Offset.WeakEx
