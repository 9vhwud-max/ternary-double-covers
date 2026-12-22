import Ternary.IrisPointKernel

/-! Every full mixed cover supplies an exact capacity in each projected row. -/
namespace Ternary.IrisPoint
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode Beacon
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+3))}

abbrev Slot (d : Nat) := Bool × Box (d+3)
def slots (A M : List (Box (d+3))) : List (Slot d) :=
  A.map (fun b => (false,b)) ++ M.map (fun b => (true,b))

def base (b : Slot d) : Box d := tail b.2
def price (b : Slot d) := (if b.1 then 2 else 1) * prefixSize b.2
def rate (b : Slot d) := 16 / price b
def width (b : Box d) := 2^pairs b * 4^(d-pairs b)

theorem exactRate (b : Slot d) : price b * rate b = 16 := by
  unfold rate price prefixSize
  rcases Flare.sizes b.2.1 with a|a <;>
    rcases Flare.sizes b.2.2.1 with c|c <;>
      rcases Flare.sizes b.2.2.2.1 with f|f <;>
        cases b.1 <;> simp [a,c,f]

theorem slotTotal (A M : List (Box (d+3))) (f : Slot d → Nat) :
    total (slots A M) f = total A (fun b => f (false,b)) + total M (fun b => f (true,b)) := by
  simp [slots,total,Function.comp_def]

private theorem volume (x : Window d) : mass x (fun _ => 2) = 2*3^stars x := by
  induction d with
  | zero => rfl
  | succ n ih =>
    cases h : x.1 <;> simp only [stars,h,mass,ih,Nat.pow_succ,ite_true,ite_false,
      reduceCtorEq] <;> omega

theorem capacity (h : Mixed A M) (x : Window d) :
    total (slots A M) (fun b => price b * vol x (base b)) = 54*3^stars x := by
  let t : Window (d+3) := (none,none,none,x)
  have f : total A (vol t) + 2*total M (vol t) = 2*3^stars t := by
    rw [←mass_tally,←mass_tally,←mass_mul,←mass_add,funext h,volume]
  have v (b : Box (d+3)) : vol t b = prefixSize b * vol x (tail b) := by
    change size b.1 * (size b.2.1 * (size b.2.2.1 * vol x (tail b))) = _
    unfold prefixSize
    ac_rfl
  simp only [slotTotal,price,base,ite_true,ite_false,reduceCtorEq,Nat.one_mul,
    Nat.mul_assoc 2 (prefixSize _),total_scale,←v]
  rw [f]
  simp only [t,stars,ite_true,Nat.pow_succ]
  omega

private theorem reweight (f : Window d → Nat) :
    census 1 1 (fun x => 3^stars x*f x) = census 3 1 f := by
  induction d with
  | zero => simp [stars,census]
  | succ n ih =>
    rw [census,census,←ih]
    apply congrArg (census 1 1);funext x
    simp only [stars,ite_true,ite_false,reduceCtorEq,Nat.pow_succ];grind

theorem exchange {α : Type} (L : List α) (F : α → Window d → Nat) :
    total L (fun b => census 1 1 (F b)) = census 1 1 (fun x => total L (fun b => F b x)) := by
  induction L with
  | nil => simp [census_const]
  | cons b L ih => simp only [total_cons,census_add,ih]

theorem row (h : Mixed A M) (b : Box d) :
    total (slots A M) (fun c => price c * contact b (base c)) = 54*width b := by
  unfold contact
  simp only [←census_mul]
  rw [exchange (slots A M) (fun c x => price c * (oddHit x b * vol x (base c)))]
  have e (x : Window d) :
      total (slots A M) (fun c => price c * (oddHit x b * vol x (base c))) =
        54*(3^stars x * oddHit x b) := by
    simp only [Nat.mul_left_comm _ (oddHit x b),total_scale,capacity h]
    ac_rfl
  rw [funext e,census_mul,reweight]
  unfold width oddHit
  rw [odd_box]

end Ternary.IrisPoint
