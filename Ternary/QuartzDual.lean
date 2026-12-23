import Ternary.QuartzEnergy

/-! An integral surplus for an arbitrary list of masks hitting the
residual windows of a nonempty all-pair list. No partition or
pointwise multiplicity bound is assumed of the masks. -/
namespace Ternary.Quartz
open Lower Chart SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon
set_option maxHeartbeats 2600000
variable {d : Nat} {A : List (Box d)} {x : Window d} {i : Fin d}

variable {M : List (Box d)}

def full : (n : Nat) → Mask n
  | 0 => ()
  | n+1 => (true,full n)

def bonus (b : Box d) := if inside (full d) (support b) then 1 else 0
def test (x : Window d) := plus (full d) x

theorem binary (x : Window d) : test x = 0 ∨ test x = 2 := by
  unfold test plus;split <;> omega

theorem complete (b : Box d) : bonus b=1 ↔ ∀ i, ∃ v, axis b i=.omitOne v := by
  induction d with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ n ih =>
    have step : bonus b = isPair b.1 * bonus b.2 := by
      cases e : b.1 <;> simp [bonus,inside,full,SupportCode.support,e,pairBit,isPair]
    rw [step]
    cases e : b.1 with
    | one v =>
      constructor
      · simp [isPair]
      intro h
      obtain ⟨j,u⟩ := h 0
      change b.1=.omitOne j at u
      rw [e] at u;contradiction
    | omitOne v =>
      rw [show isPair (.omitOne v)=1 from rfl,Nat.one_mul,ih]
      constructor
      · intro h i
        cases i using Fin.cases with
        | zero => exact ⟨v,e⟩
        | succ i => exact h i
      exact fun h i => h i.succ

theorem testCount (d : Nat) : census 1 1 (@test d)=2^d*2^d+2^d := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have u (y : Window n) :
        1*test (d:=n+1) (none,y) +
        1*(test (d:=n+1) (some 0,y)+test (d:=n+1) (some 1,y)+test (d:=n+1) (some 2,y)) =
        2+2*test y := by
      cases e : dot (full n) y <;> simp [test,plus,dot,full,e]
    rw [census]
    simp only [u,census_add,census_const,census_mul,ih,show 1+3*1=2*2 by rfl,
      Nat.mul_pow,Nat.pow_succ]
    grind

theorem censusMark (A : List (Box d)) :
    census 1 1 (fun x => test x * count A x) = 2^d*(A.length+total A bonus) := by
  unfold count test
  simp only [←total_scale]
  rw [census_total 1 1 A (fun x b => plus (full d) x * oddHit x b)]
  have e (b : Box d) : census 1 1 (fun x => plus (full d) x * oddHit x b) =
      2^d + 2^d * bonus b := mark_count (full d) b
  simp only [e,total_plus,total_const,total_scale,Nat.mul_add]

private theorem congr (b : Box d) (x : Window d) (p : bonus b=1) :
    (test x=2 → vol x b % 4=oddHit x b) ∧ (test x=0 → vol x b % 2=0) := by
  induction d with
  | zero => exact ⟨fun _ => rfl,fun h => False.elim (by change 2=0 at h;contradiction)⟩
  | succ n ih =>
    obtain ⟨v,e⟩ := (complete b).mp p 0
    change b.1=.omitOne v at e
    have z := ih b.2 x.2 ((complete _).mpr (fun i => (complete b).mp p i.succ))
    have w := binary x.2
    have eq : test x = if x.1=none then 2-test x.2 else test x.2 := by
      cases a : x.1 <;> cases f : dot (full n) x.2 <;> simp [test,plus,full,a,dot,f]
    unfold oddHit at *
    rw [eq,vol,e]
    cases y : x.1 with
    | none =>
      rw [show overlap none (.omitOne v)=2 from side_mass _];simp only [ite_true];omega
    | some j =>
      have a : overlap (some j) (.omitOne v)=0 ∨ overlap (some j) (.omitOne v)=1 := by
        simp [overlap,Side.hit];grind
      rcases a with a|a <;> simp [a] <;> omega

theorem vanish (a : ∀ b ∈ A, bonus b=1) (u : test x=2) (z : count A x=0) :
    CometCore.bit A x=0 := by
  have e : total A (vol x)%4=0 := by
    induction A with
    | nil => rfl
    | cons b L ih =>
      have q := (congr b x (a _ List.mem_cons_self)).1 u
      change oddHit x b + count L x=0 at z
      have t := ih (fun c m => a c (List.mem_cons_of_mem _ m)) (by omega)
      rw [total_cons];omega
  unfold CometCore.bit;omega

theorem atPointTest (x : Point d) : test (Mixed.pointWindow x)=2 := by
  have e : dot (full d) (Mixed.pointWindow x)=false := by
    induction d with
    | zero => rfl
    | succ n ih => simp [full,Mixed.pointWindow,dot,ih]
  simp [test,plus,e]

theorem entry (f : Window d → Nat) (x : Window d) : f x ≤ census 1 1 f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨u,x⟩ := x
    rw [census]
    apply Nat.le_trans _ (ih _ x)
    simp only [Nat.one_mul]
    cases u with
    | none => omega
    | some j => rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega

theorem strict {f g : Window d → Nat} (le : ∀ w, f w ≤ g w)
    (h : f x < g x) : census 1 1 f < census 1 1 g := by
  have e : g = fun y => f y + (g y-f y) := funext (fun y => (Nat.add_sub_of_le (le y)).symm)
  have u := entry (fun y => g y-f y) x
  conv => rhs;rw [e,census_add]
  omega

end Ternary.Quartz
