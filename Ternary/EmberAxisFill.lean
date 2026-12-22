import Ternary.EmberAxisClip

/-! A signed repair for any pointwise-even weighted list. Overloads
are clipped in pairs. Holes can be filled by any exact partition,
in particular by one mask per point. -/
namespace Ternary.EmberAxis
open Lower DawnMix Cycle
open scoped Classical
set_option maxHeartbeats 1500000

variable {d : Nat}

def volume : {d : Nat} → (Point d → Nat) → Nat
  | 0, f => f ()
  | d+1, f => volume (d:=d) (fun t => f (0,t)) + volume (d:=d) (fun t => f (1,t)) +
    volume (d:=d) (fun t => f (2,t))

theorem volume_add (f g : Point d → Nat) :
    volume (fun t => f t + g t) = volume f + volume g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    conv => rhs; rw [volume,volume]
    rw [volume,ih,ih,ih];omega

theorem volume_mul (c : Nat) (f : Point d → Nat) :
    volume (fun t => c*f t) = c*volume f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    conv => rhs; rw [volume]
    rw [volume,ih,ih,ih];grind

theorem volume_le {f g : Point d → Nat} (h : ∀ y, f y ≤ g y) : volume f ≤ volume g := by
  induction d with
  | zero => exact h ()
  | succ d ih =>
    rw [volume,volume]
    apply Nat.add_le_add
    · apply Nat.add_le_add <;> apply ih <;> intro y <;> apply h
    · apply ih;intro y; apply h

def consP (i : Fin 3) (x : Point d) : Point (d+1) := (i,x)
def unitP : Point 0 := ()

private theorem sumPre (a : Fin 3) (X : List (Point d)) (y : Point (d+1)) :
    total (X.map (fun x => consP a x)) (fun x => dot x y) =
      (Side.one a).hit y.1 * total X (fun x => dot x y.2) := by
  induction X with
  | nil => simp [total]
  | cons x X ih =>
    change dot (d:=d+1) (consP a x) y + total (X.map (fun x => consP a x)) (fun x => dot x y) = _
    rw [ih,total_cons,Nat.mul_add]
    rw [dotStep (consP a x) y];rfl

theorem enumerate (f : Point d → Nat) :
    ∃ X : List (Point d), X.length = volume f ∧
       ∀ y, total X (fun x => dot x y) = f y := by
  induction d with
  | zero =>
    refine ⟨List.replicate (f unitP) unitP,by rw [List.length_replicate];rfl,fun y => ?_⟩
    cases y
    have a : dot unitP unitP = 1 := by simp [dot]
    change (List.map (fun x : Point 0 => dot x unitP) (List.replicate (f unitP) unitP)).sum = _
    rw [List.map_replicate,a]
    simp; rfl
  | succ d ih =>
    obtain ⟨A,k,a⟩ := ih (fun x => f (0,x))
    obtain ⟨B,l,b⟩ := ih (fun x => f (1,x))
    obtain ⟨C,m,c⟩ := ih (fun x => f (2,x))
    let pre (i : Fin 3) (T : List (Point d)) : List (Point (d+1)) := T.map (fun x => consP i x)
    refine ⟨pre 0 A ++ pre 1 B ++ pre 2 C,by simp [pre,volume,k,l,m,Nat.add_assoc],fun y => ?_⟩
    have app (U V : List (Point (d+1))) :
        total (U++V) (fun x => dot x y) =
          total U (fun x => dot x y) + total V (fun x => dot x y) := by simp [total]
    rw [app,app]
    unfold pre
    rw [sumPre 0 A y,sumPre 1 B y,sumPre 2 C y,a,b,c]
    obtain ⟨i,z⟩ := y
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp [Side.hit]

def atom : {d : Nat} → Point d → Box d
  | 0, _ => ()
  | _+1,x => (.one x.1,atom x.2)

theorem atomHit (x y : Point d) : hit (atom x) y = dot x y := by
  induction d with
  | zero => cases x;cases y;simp [dot,hit];rfl
  | succ d ih => rw [dotStep,hit,atom];simp only [ih]

theorem masksFor (f : Point d → Nat) :
    ∃ M : List (Box d), M.length = volume f ∧ ∀ y, tally M y = f y := by
  obtain ⟨X,k,h⟩ := enumerate f
  refine ⟨X.map atom,by simp [k],fun y => ?_⟩
  rw [←h]
  simp [tally,List.map_map,Function.comp_def,atomHit,total]

theorem repair (lo : Floor d) (A : Bag d) (E : List (Box d)) (f : Point d → Nat)
    (h : ∀ y, mass A y + 2*tally E y = 2 + 2*f y) :
    2^d ≤ price A + E.length + volume f * (2*(d-1)) := by
  obtain ⟨X,k,a⟩ := enumerate f
  let D : Bag d := ⟨A.s,A.m++E⟩
  have e (y) : mass D y = 2 + 2*total X (fun x => dot x y) := by
    rw [a,←h];simp only [D,mass,count_join];omega
  obtain ⟨B,z,u⟩ := trim D X (fun _ => 2) e
  have := floorPrice (L:=B) lo u
  rw [k] at z
  simp only [price,D,List.length_append] at *
  omega

end Ternary.EmberAxis
