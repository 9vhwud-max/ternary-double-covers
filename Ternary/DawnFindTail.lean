import Ternary.DawnFindAxis
namespace Ternary.DawnFind
open Lower CometCore Chart
set_option maxHeartbeats 2000000

variable {d : Nat}

def tail : {n : Nat} → Box n → Point n → Fin n → Nat
  | 0, _, _ => Fin.elim0
  | _+1, b, t => Fin.cases (motive:= fun _ => Nat)
      (hit b.2 t.2) (fun j => b.1.hit t.1 * tail b.2 t.2 j)

theorem project (b : Box d) (t : Point d) (i : Fin d) (k : Fin 3) :
    hit b (put t i k) = (axis b i).hit k * tail b t i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    change b.1.hit t.1 * hit b.2 (put t.2 j k) = (axis b.2 j).hit k *
      (b.1.hit t.1 * tail b.2 t.2 j)
    rw [ih];ac_rfl

theorem extract (b : Box d) (t : Point d) (i : Fin d) :
    hit b t = (axis b i).hit (axis t i) * tail b t i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    change b.1.hit t.1 * hit b.2 t.2 = (axis b.2 j).hit (axis t.2 j) *
      (b.1.hit t.1 * tail b.2 t.2 j)
    rw [ih b.2 t.2 j];ac_rfl

theorem install (b : Box d) (t : Point d) (i : Fin d) (s : Side) :
    hit (put b i s) t = s.hit (axis t i) * tail b t i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    change b.1.hit t.1 * hit (put b.2 j s) t.2 = s.hit (axis t.2 j) *
      (b.1.hit t.1 * tail b.2 t.2 j)
    rw [ih];ac_rfl

theorem tailBit (b : Box d) (t : Point d) (i : Fin d) :
    tail b t i ≤ 1 := by
  have q := hitBit (put b i (.one (axis t i))) t
  rw [install] at q
  simp [Side.hit] at q
  omega

theorem attained (b : Box d) : ∃ t, hit b t = 1 := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := ih b.2
    have f (s : Side) : ∃ k, s.hit k = 1 := by cases s with
      | one i | omitOne i => revert i;decide
    obtain ⟨k,u⟩ := f b.1
    exact ⟨(k,t),by simp [hit,h,u]⟩

def heads (i : Fin d) (b : Box d) := axis b i
def traceAt (t : Point d) (i : Fin d) (p : Fin 3 × Option (Fin 3)) (L : List (Box d)) :=
  tally L (put t i p.1) + (p.2.map (fun k => tally L (put t i k))).getD 0

def vanishes (L : List (Box d)) (i : Fin d) :=
  ∀ t, total L (fun b => tail b t i) % 2 = 0

theorem visible (L : List (Box d)) (i : Fin d) (p : Fin 3 × Option (Fin 3))
    (e : ∀ t, tally L t % 2 = 0) :
    vanishes (L.filter (focus p ∘ heads i)) i := by
  intro t
  have g (A : List (Box d)) :
      total (A.filter (focus p ∘ heads i)) (fun b => tail b t i) % 2 =
      traceAt t i p A % 2 := by
    induction A with
    | nil => cases r : p.2 <;> simp [traceAt,r,tally,total]
    | cons b A ih =>
      have y (k) : tally (b::A) (put t i k) =
          (axis b i).hit k * tail b t i + tally A (put t i k) := by
        simp [tally,project]
      have z := tailBit b t i
      rcases (show tail b t i=0 ∨ tail b t i=1 by omega) with w|w <;>
        rw [List.filter_cons] <;> split <;> rename_i eq <;>
        cases r : p.2 with
      | none =>
        simp only [traceAt,r,y,w,total_cons,Option.map_none,Option.getD_none,
          Nat.mul_zero,Nat.mul_one] at ih ⊢
        simp [Function.comp,focus,heads,r] at eq
        omega
      | some k =>
        simp only [traceAt,r,y,w,total_cons,Option.map_some,Option.getD_some,
          Nat.mul_zero,Nat.mul_one] at ih ⊢
        simp [Function.comp,focus,heads,r] at eq
        omega
  rw [g]
  cases r : p.2 with
  | none => simp [traceAt,r,e]
  | some k =>
    have := e (put t i p.1)
    have := e (put t i k)
    simp [traceAt,r];omega

end Ternary.DawnFind
