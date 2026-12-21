import Ternary.BeaconPrice

namespace Ternary.CometInd
open Active Active.Refine Lower Chart SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {L : List (Box d)} {x : Window d} {b c : Box d}

/-- A true intersection of two boxes in the original cube. -/
def inter (b c : Box d) := fun t => hit b t * hit c t
def live (b c : Box d) := ∃ t, inter b c t ≠ 0
noncomputable def adj (b c : Box d) := if live b c then 1 else 0
def trace (x : Window d) (b c : Box d) := mass x (inter b c)
def lit (x : Window d) (b c : Box d) := trace x b c % 2

private theorem bit (b : Box d) (t : Point d) : hit b t = 0 ∨ hit b t = 1 := by
  induction d with
  | zero => exact Or.inr rfl
  | succ d ih =>
    rw [hit];rcases ih b.2 t.2 with e|e
    · simp [e]
    simp only [e,Nat.mul_one]
    cases b.1 <;> simp [Side.hit] <;> grind

theorem meet (h : live b c) : ∃ a, inter b c = hit a := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ n ih =>
    obtain ⟨t,u⟩ := h
    have point (p : Point (n+1)) : inter b c p =
        b.1.hit p.1 * c.1.hit p.1 * inter b.2 c.2 p.2 := by
      simp only [inter,hit];ac_rfl
    rw [point] at u
    obtain ⟨a,m⟩ := ih (b:=b.2) (c:=c.2)
      ⟨t.2,fun f => u (by rw [f,Nat.mul_zero])⟩
    have step : ∀ s t : Side, ∀ j, s.hit j * t.hit j ≠ 0 →
        ∃ q : Side, ∀ i, s.hit i * t.hit i = q.hit i := by
      intro s t
      cases s with
      | one i | omitOne i =>
        cases t with
        | one j | omitOne j =>
          rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
          rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
          first | exact fun _ _ => ⟨.one 0,by decide⟩
                | exact fun _ _ => ⟨.one 1,by decide⟩
                | exact fun _ _ => ⟨.one 2,by decide⟩
                | exact fun _ _ => ⟨.omitOne 0,by decide⟩
                | exact fun _ _ => ⟨.omitOne 1,by decide⟩
                | exact fun _ _ => ⟨.omitOne 2,by decide⟩
                | intro k n;apply False.elim;revert n k;decide
    obtain ⟨s,e⟩ := step b.1 c.1 t.1 (fun h => u (by rw [h,Nat.zero_mul]))
    refine ⟨(s,a),?_⟩;funext p;rw [point,e,m];rfl

theorem vanished (h : ¬ live b c) (x : Window d) : lit x b c = 0 := by
  have z : inter b c = fun _ => 0 := funext (fun t => Classical.byContradiction (fun a => h ⟨t,a⟩))
  rw [lit,trace,z]
  have t := mass_mul x 0 (fun _ => 1)
  simpa using congrArg (·%2) t

theorem amount (b c : Box d) :
    census 1 1 (fun x => lit x b c) = 2^d * adj b c := by
  by_cases h : live b c
  · obtain ⟨a,m⟩ := meet h
    simp only [lit,trace,m,mass_hit,adj,ite_eq_left h,Nat.mul_one]
    exact odd_count a
  simp [vanished h,census_const,adj,h]

theorem swap (x : Window d) (b c : Box d) : trace x b c = trace x c b := by
  have a : inter b c = inter c b := funext (fun t => Nat.mul_comm _ _)
  rw [trace,a,trace]

theorem loop (x : Window d) (b : Box d) : trace x b b = vol x b := by
  have a : inter b b = hit b := by
    funext t;unfold inter;rcases bit b t with e|e <;> simp [e]
  rw [trace,a,mass_hit]

theorem row (h : Double L) (x : Window d) (b : Box d) :
    total L (trace x b) = 2*vol x b := by
  have a (T : List (Box d)) :
      total T (trace x b) = mass x (fun t => hit b t * tally T t) := by
    induction T with
    | nil =>
      have z := mass_mul x 0 (fun _ => 1)
      simpa [tally] using z.symm
    | cons c T ih =>
      have y (t) : tally (c::T) t = hit c t + tally T t := by simp [tally]
      simp only [y,Nat.mul_add,mass_add,total_cons,ih,trace];rfl
  rw [a]
  simp only [h _,Nat.mul_comm _ 2,mass_mul,mass_hit]

end Ternary.CometInd
